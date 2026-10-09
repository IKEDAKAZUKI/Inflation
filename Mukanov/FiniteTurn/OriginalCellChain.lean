import Mukanov.FiniteTurn.CellTimeBudget
import Mukanov.FiniteTurn.Cells.Links17
import Mukanov.FiniteTurn.Cells.Links18
import Mukanov.FiniteTurn.Cells.Links19
import Mukanov.FiniteTurn.Cells.Batch00
import Mukanov.FiniteTurn.Cells.Batch01
import Mukanov.FiniteTurn.Cells.Batch02
import Mukanov.FiniteTurn.Cells.Batch03
import Mukanov.FiniteTurn.Cells.Batch04
import Mukanov.FiniteTurn.Cells.Batch05
import Mukanov.FiniteTurn.Cells.Batch06
import Mukanov.FiniteTurn.Cells.Batch07
import Mukanov.FiniteTurn.Cells.Batch08
import Mukanov.FiniteTurn.Cells.Batch09
import Mukanov.FiniteTurn.Cells.Batch10
import Mukanov.FiniteTurn.Cells.Batch11
import Mukanov.FiniteTurn.Cells.Batch12
import Mukanov.FiniteTurn.Cells.Batch13
import Mukanov.FiniteTurn.Cells.Batch14
import Mukanov.FiniteTurn.Cells.Batch15
import Mukanov.FiniteTurn.Cells.Batch16
import Mukanov.FiniteTurn.Cells.Batch17
import Mukanov.FiniteTurn.Cells.Batch18
import Mukanov.FiniteTurn.Cells.Batch19

/-! All 618 accepted cells have exact integer endpoint agreement.
The error theorem below has no supplied approximation, residual or inverse premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Mukanov
open Set
open scoped Matrix.Norms.L2Operator





















def originalCells : List FiniteTurnCellData := (originalCellsBatch00++(originalCellsBatch01++(originalCellsBatch02++(originalCellsBatch03++(originalCellsBatch04++(originalCellsBatch05++(originalCellsBatch06++(originalCellsBatch07++(originalCellsBatch08++(originalCellsBatch09++(originalCellsBatch10++(originalCellsBatch11++(originalCellsBatch12++(originalCellsBatch13++(originalCellsBatch14++(originalCellsBatch15++(originalCellsBatch16++(originalCellsBatch17++(originalCellsBatch18++originalCellsBatch19)))))))))))))))))))

theorem original_cells_all_valid : ∀ c ∈ originalCells,c.Valid := by
  intro c hc
  simp only [originalCells,List.mem_append] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19
  · exact original_cells_batch00_valid c h0
  · exact original_cells_batch01_valid c h1
  · exact original_cells_batch02_valid c h2
  · exact original_cells_batch03_valid c h3
  · exact original_cells_batch04_valid c h4
  · exact original_cells_batch05_valid c h5
  · exact original_cells_batch06_valid c h6
  · exact original_cells_batch07_valid c h7
  · exact original_cells_batch08_valid c h8
  · exact original_cells_batch09_valid c h9
  · exact original_cells_batch10_valid c h10
  · exact original_cells_batch11_valid c h11
  · exact original_cells_batch12_valid c h12
  · exact original_cells_batch13_valid c h13
  · exact original_cells_batch14_valid c h14
  · exact original_cells_batch15_valid c h15
  · exact original_cells_batch16_valid c h16
  · exact original_cells_batch17_valid c h17
  · exact original_cells_batch18_valid c h18
  · exact original_cells_batch19_valid c h19

theorem original_cells_exact_chain :
    AnchoredCellChain (-6) initialCellAnchor 6 originalCell0617.rightAnchor originalCells := by
  unfold originalCells

  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch00_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch01_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch02_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch03_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch04_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch05_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch06_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch07_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch08_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch09_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch10_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch11_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch12_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch13_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch14_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch15_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch16_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch17_linked
  apply anchored_cell_chain_append _ _ _ _ _ _ _ _ original_cells_batch18_linked
  exact original_cells_batch19_linked

theorem original_cells_count : originalCells.length=618 := by decide +kernel

/-- Each accepted cell encloses the SAME auxiliary normalization of the original flow. -/
theorem original_cells_uniform_error :
    ∀ c ∈ originalCells,∀ N ∈ Icc (c.left:ℝ) (c.right:ℝ),
      ‖(c.approximation N)⁻¹*Bosonic.finiteTurnCertificateFrame originalFiniteTurn N-1‖ ≤
        cellTimeBudget (c.right:ℝ) ∧
      ‖Bosonic.finiteTurnCertificateFrame originalFiniteTurn N-c.approximation N‖ ≤
        (finiteCellPropagatorBound c:ℝ)*cellTimeBudget (c.right:ℝ) := by
  have hi : ‖(anchorReal initialCellAnchor)⁻¹*Bosonic.finiteTurnCertificateFrame originalFiniteTurn (-6)-1‖ ≤
      cellTimeBudget (-6) := by
    rw [initial_cell_anchor_real,Bosonic.finite_turn_certificate_frame_initial]
    simp [cellTimeBudget]
  exact (anchored_cell_chain_error (Bosonic.finiteTurnCertificateFrame originalFiniteTurn)
    (Bosonic.finite_turn_certificate_frame_derivative originalFiniteTurn) (-6) 6 initialCellAnchor
    originalCell0617.rightAnchor originalCells original_cells_exact_chain original_cells_all_valid (by simpa only [Rat.cast_neg,Rat.cast_ofNat] using hi)).2

theorem original_cell_0192_member : originalCell0192 ∈ originalCells := by
  simp only [originalCells,List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [originalCellsBatch06,List.mem_cons,List.not_mem_nil,or_false]; tauto)))))))

theorem original_cell_0473_member : originalCell0473 ∈ originalCells := by
  simp only [originalCells,List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [originalCellsBatch14,List.mem_cons,List.not_mem_nil,or_false]; tauto)))))))))))))))

theorem original_cell_0517_member : originalCell0517 ∈ originalCells := by
  simp only [originalCells,List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [originalCellsBatch16,List.mem_cons,List.not_mem_nil,or_false]; tauto)))))))))))))))))

theorem original_cell_0537_member : originalCell0537 ∈ originalCells := by
  simp only [originalCells,List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [originalCellsBatch16,List.mem_cons,List.not_mem_nil,or_false]; tauto)))))))))))))))))

theorem original_cell_0617_member : originalCell0617 ∈ originalCells := by
  simp only [originalCells,List.mem_append]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by simp only [originalCellsBatch19,List.mem_cons,List.not_mem_nil,or_false]; tauto))))))))))))))))))))

end Mukanov
