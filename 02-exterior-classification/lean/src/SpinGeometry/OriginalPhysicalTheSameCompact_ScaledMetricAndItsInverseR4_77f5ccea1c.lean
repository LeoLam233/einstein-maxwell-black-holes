
import C30RSeatSpin.OriginalPhysicalTheSameScaledMetricAndItsOwnLogJetBoundBothOriginalCylindricalGaussCurrentsWithoutAnyReciprocalLapseR2
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Uniform convergence to the same positive model on a true compact annular
window already pays the original metric, density and inverse there. No
independent uniform inverse estimate or reciprocal lapse is needed. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

private abbrev M₃ := Matrix Ix3 Ix3 ℝ

private def actualCompactEndMatrixSize (m : M₃) : ℝ :=
  ∑i : Ix3,∑j : Ix3,|m i j|

private theorem actual_compact_end_matrix_size_nonneg (A : M₃) :
    0≤actualCompactEndMatrixSize A := by
  unfold actualCompactEndMatrixSize
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))

private theorem actual_compact_end_matrix_size_least_slot (A : M₃) (i j : Ix3) :
    |A i j|≤actualCompactEndMatrixSize A := by
  unfold actualCompactEndMatrixSize
  calc
    |A i j|≤∑k : Ix3,|A i k| :=
      Finset.single_le_sum (f:=fun k : Ix3=>|A i k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    _≤∑a : Ix3,∑k : Ix3,|A a k| :=
      Finset.single_le_sum (f:=fun a : Ix3=>∑k : Ix3,|A a k|)
        (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (Finset.mem_univ i)

private theorem actual_compact_end_matrix_size_continuous :
    Continuous actualCompactEndMatrixSize := by
  have slot (i j : Ix3) : Continuous (fun A : M₃=>A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  unfold actualCompactEndMatrixSize
  exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>(slot i j).abs))

private theorem actual_compact_end_inverse_continuous_at_positive_determinant
    (A : M₃) (h : 0<A.det) :
    ContinuousAt (fun B : M₃=>B⁻¹) A := by
  apply continuousAt_matrix_inv
  have fn : (Ring.inverse : ℝ→ℝ)=fun x=>x⁻¹ := by
    funext x
    change Ring.inverse x=x⁻¹
    rw [Ring.inverse_eq_inv]
  rw [fn]
  exact (continuousAt_inv₀ (show (A.det : ℝ)≠0 from h.ne') : ContinuousAt (Inv.inv : ℝ→ℝ) A.det)

theorem the_same_actual_compact_positive_cylinder_limit_supplies_uniform_original_metric_and_inverse_slots_on_every_late_scaled_window
    {X I : Type*} [TopologicalSpace X] (W : Set X) (Wc : IsCompact W)
    (l : Filter I) (g : I→X→M₃) (g₀ : X→M₃)
    (gc : ContinuousOn g₀ W) (gp : ∀x∈W,0<(g₀ x).det)
    (limit : TendstoUniformlyOn g g₀ l W) :
    ∃ B d : ℝ,0<B ∧ 0<d ∧ ∀ᶠ s in l,∀x∈W,
      d≤(g s x).det ∧ (∀i j,|g s x i j|≤B ∧ |(g s x)⁻¹ i j|≤B) ∧
      Real.sqrt (g s x).det≤Real.sqrt (6*B^3) := by
  by_cases Wn : W.Nonempty
  · let H : M₃→ℝ := fun A=>actualCompactEndMatrixSize A+actualCompactEndMatrixSize A⁻¹
    have Hn (A : M₃) : 0≤H A :=
      add_nonneg (actual_compact_end_matrix_size_nonneg _) (actual_compact_end_matrix_size_nonneg _)
    have Hd : Continuous (Matrix.det : M₃→ℝ) := continuous_id.matrix_det
    have Hc (A : M₃) (a : 0<A.det) : ContinuousAt H A :=
      actual_compact_end_matrix_size_continuous.continuousAt.add
        (actual_compact_end_matrix_size_continuous.continuousAt.comp
          (actual_compact_end_inverse_continuous_at_positive_determinant A a))
    have cD : ContinuousOn (fun x=>(g₀ x).det) W := Hd.comp_continuousOn gc
    have cH : ContinuousOn (fun x=>H (g₀ x)) W := by
      intro x hx
      exact (Hc _ (gp x hx)).comp_continuousWithinAt (gc x hx)
    obtain ⟨m,hm,md⟩ := Wc.exists_isMinOn (f:=fun x=>(g₀ x).det) Wn cD
    obtain ⟨n,hn,nh⟩ := Wc.exists_isMaxOn (f:=fun x=>H (g₀ x)) Wn cH
    let d := (g₀ m).det/2
    let B := H (g₀ n)+1
    have dp : 0<d := half_pos (gp m hm)
    have Bp : 0<B := add_pos_of_nonneg_of_pos (Hn _) one_pos
    let V : Set M₃ := {A | d<A.det ∧ H A<B}
    have Vopen : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro A hA
      change d<A.det ∧ H A<B at hA
      have L : ∀ᶠ B : M₃ in 𝓝 A,d<B.det :=
        Hd.continuousAt (Ioi_mem_nhds hA.1)
      have U : ∀ᶠ B' : M₃ in 𝓝 A,H B'<B :=
        Hc A (dp.trans hA.1) (Iio_mem_nhds hA.2)
      exact L.and U
    have VK : g₀ '' W⊆V := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨(half_lt_self (gp m hm)).trans_le (md hx),(nh hx).trans_lt (by change H (g₀ n)<H (g₀ n)+1;linarith)⟩
    obtain ⟨U,UU,_,later⟩ :=
      lebesgue_number_of_compact_open (Wc.image_of_continuousOn gc) Vopen VK
    refine ⟨B,d,Bp,dp,?_⟩
    filter_upwards [limit U UU] with s hs
    intro x hx
    have high : g s x∈V := later (g₀ x) ⟨x,hx,rfl⟩ (hs x hx)
    have hD : d<(g s x).det := high.1
    have hB : actualCompactEndMatrixSize (g s x)+actualCompactEndMatrixSize (g s x)⁻¹<B := high.2
    have bound (i j : Ix3) : |g s x i j|≤B :=
      ((actual_compact_end_matrix_size_least_slot (g s x) i j).trans
        (le_add_of_nonneg_right (actual_compact_end_matrix_size_nonneg _))).trans hB.le
    have rev (i j : Ix3) : |(g s x)⁻¹ i j|≤B :=
      ((actual_compact_end_matrix_size_least_slot (g s x)⁻¹ i j).trans
        (le_add_of_nonneg_left (actual_compact_end_matrix_size_nonneg _))).trans hB.le
    refine ⟨hD.le,fun i j=>⟨bound i j,rev i j⟩,?_⟩
    exact (the_same_scaled_metric_controls_its_actual_determinant_density_above_and_below_from_its_own_direct_and_inverse_entries
      (g s x) B B Bp.le Bp (dp.trans hD) bound rev).2
  · exact ⟨1,1,one_pos,one_pos,Filter.Eventually.of_forall (fun _ x hx=>(Wn ⟨x,hx⟩).elim)⟩
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_same_actual_compact_positive_cylinder_limit_supplies_uniform_original_metric_and_inverse_slots_on_every_late_scaled_window
