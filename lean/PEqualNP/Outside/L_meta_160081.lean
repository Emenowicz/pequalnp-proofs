import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160081

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160081

theorem PEqualNP.Outside.L_meta_160081 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437173739817795584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_160081.circ, PEqualNP.Outside.L_meta_160081.fan, ?_⟩
  decide
