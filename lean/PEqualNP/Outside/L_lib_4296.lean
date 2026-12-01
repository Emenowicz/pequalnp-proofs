import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4296_aux

def a0 : Fin 7 → Bool := fun _ => false
def a4 : Fin 7 → Bool := fun i => decide (i = 2)
def a29 : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4)
def x25 : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 3 ∨ i = 4)
def cc : (Fin 7 → Bool) → ZMod 4 := fun p =>
  if p = a0 then 1 else if p = a4 then 3 else if p = a29 then 1 else 0
def T : Finset (Fin 7 → Bool) := {a0, a4, a29}

theorem sum_supp (R S : Finset (Fin 7 → Bool)) (hS : S ⊆ R) (f : (Fin 7 → Bool) → ZMod 4)
    (hf : ∀ p, p ∉ S → f p = 0) : ∑ p ∈ R, f p = ∑ p ∈ S, f p :=
  (Finset.sum_subset hS (fun p _ hp => hf p hp)).symm

theorem cc_zero (p : Fin 7 → Bool) (hp : p ∉ T) : cc p = 0 := by
  simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp [cc, h1, h2, h3]

end PEqualNP.Outside.L_lib_4296_aux

open PEqualNP.Outside.L_lib_4296_aux in
theorem PEqualNP.Outside.L_lib_4296 : (¬ (
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 33, 35, 37, 39, 48, 50, 52, 54, 73, 75, 77, 79, 88, 90, 92, 94, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel)) := by
  intro h
  dsimp only at h
  have hx := Finset.ext_iff.mp h x25
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine absurd (hx.mp ⟨cc, ?_, ?_⟩) (by decide)
  · rw [sum_supp _ T ?_ _ (fun p hp => by rw [cc_zero p hp])]
    · decide
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
  · intro i
    rw [sum_supp _ T ?_ _ (fun p hp => by rw [cc_zero p hp, zero_mul])]
    · revert i; decide
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
