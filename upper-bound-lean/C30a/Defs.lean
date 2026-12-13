module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Av1324C30aUB

def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    ¬ (σ i < σ k ∧ σ k < σ j ∧ σ j < σ l)

def Avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → P i → P j → P k →
    ¬ (σ i < σ k ∧ σ k < σ j)

def Avoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → P i → P j → P k →
    ¬ (σ j < σ i ∧ σ i < σ k)

instance instDecidableAvoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  @Fintype.decidableForallFintype _ _ (fun _ =>
    @Fintype.decidableForallFintype _ _ (fun _ =>
      @Fintype.decidableForallFintype _ _ (fun _ =>
        @Fintype.decidableForallFintype _ _ (fun _ =>
          inferInstance) _) _) _) _

instance instDecidableAvoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [hP : DecidablePred P] :
    Decidable (Avoids132 σ P) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j =>
      @Fintype.decidableForallFintype _ _ (fun k =>
        haveI := hP i; haveI := hP j; haveI := hP k; inferInstance) _) _) _

instance instDecidableAvoids213 {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [hP : DecidablePred P] :
    Decidable (Avoids213 σ P) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j =>
      @Fintype.decidableForallFintype _ _ (fun k =>
        haveI := hP i; haveI := hP j; haveI := hP k; inferInstance) _) _) _

def Domino (n : ℕ) : Type :=
  { pk : Equiv.Perm (Fin n) × Fin (n + 1) //
    Avoids1324 pk.1 ∧
    Avoids132 pk.1 (fun i => (pk.1 i).val < pk.2.val) ∧
    Avoids213 pk.1 (fun i => pk.2.val ≤ (pk.1 i).val) }

instance instFintypeDomino (n : ℕ) : Fintype (Domino n) :=
  Subtype.fintype (fun pk : Equiv.Perm (Fin n) × Fin (n + 1) =>
    Avoids1324 pk.1 ∧
    Avoids132 pk.1 (fun i => (pk.1 i).val < pk.2.val) ∧
    Avoids213 pk.1 (fun i => pk.2.val ≤ (pk.1 i).val))

def TargetStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤
      C * ((1027341 : ℝ) / 78125) ^ n


def ALPHA_NUM : ℕ := 117
def ALPHA_DEN : ℕ := 100
def LAM_NUM : ℕ := 185472
def LAM_DEN : ℕ := 100000
def CERT_SCALE : ℕ := 1000000

def noCBCount : Bool → List Bool → List Bool → ℕ
  | _, [], _ => 1
  | _, _, [] => 1
  | lastC, u0 :: us, v0 :: vs =>
    let uTerm := if lastC && u0 then 0 else noCBCount false us (v0 :: vs)
    let vTerm := noCBCount (!v0) (u0 :: us) vs
    uTerm + vTerm

def countAA : List Bool → ℕ
  | [] => 0
  | [u0] => if u0 then 0 else 1
  | u0 :: u1 :: us => (if !u0 && !u1 then 1 else 0) + countAA (u1 :: us)

def countDD : List Bool → ℕ
  | [] => 0
  | [v0] => if v0 then 1 else 0
  | v0 :: v1 :: vs => (if v0 && v1 then 1 else 0) + countDD (v1 :: vs)

def bitAt (pad : Bool) (l : List Bool) (i : ℕ) : ℕ :=
  if l.getD i pad then 1 else 0

def win6 (pad : Bool) (l : List Bool) : ℕ :=
  bitAt pad l 0 * 32 + bitAt pad l 1 * 16 + bitAt pad l 2 * 8 +
  bitAt pad l 3 * 4  + bitAt pad l 4 * 2  + bitAt pad l 5

abbrev Grid64 := List (List ℕ)

def gridGet (g : Grid64) (uw vw : ℕ) : ℕ :=
  (g.getD uw []).getD vw 0

def checkState (g0 g1 : Grid64) (lc : Bool) (uw vw : ℕ) : Bool :=
  let gCur := if lc then g1 else g0
  let p := gridGet gCur uw vw
  let u0 := (uw / 32) % 2
  let v0 := (vw / 32) % 2
  let lhs := LAM_NUM * ALPHA_NUM * p
  let uTerm :=
    if lc && (u0 == 1) then 0
    else
      let uw0 := (uw * 2) % 64
      let uw1 := (uw * 2 + 1) % 64
      let m0 := if u0 == 0 && (uw0 / 32) % 2 == 0 then ALPHA_DEN else ALPHA_NUM
      let m1 := if u0 == 0 && (uw1 / 32) % 2 == 0 then ALPHA_DEN else ALPHA_NUM
      let val0 := LAM_DEN * m0 * gridGet g0 uw0 vw
      let val1 := LAM_DEN * m1 * gridGet g0 uw1 vw
      max val0 val1
  let gNextV := if v0 == 0 then g1 else g0
  let vw0 := (vw * 2) % 64
  let vw1 := (vw * 2 + 1) % 64
  let mv0 := if v0 == 1 && (vw0 / 32) % 2 == 1 then ALPHA_DEN else ALPHA_NUM
  let mv1 := if v0 == 1 && (vw1 / 32) % 2 == 1 then ALPHA_DEN else ALPHA_NUM
  let vTerm := max (LAM_DEN * mv0 * gridGet gNextV uw vw0)
                   (LAM_DEN * mv1 * gridGet gNextV uw vw1)
  (CERT_SCALE ≤ p) && (p ≤ 1000000000) && (uTerm + vTerm ≤ lhs)

def checkRow (g0 g1 : Grid64) (lc : Bool) (uw : ℕ) : Bool :=
  (List.range 64).all (fun vw => checkState g0 g1 lc uw vw)

def checkRows (g0 g1 : Grid64) (lc : Bool) (uStart count : ℕ) : Bool :=
  (List.range count).all (fun du => checkRow g0 g1 lc (uStart + du))

end Av1324C30aUB
