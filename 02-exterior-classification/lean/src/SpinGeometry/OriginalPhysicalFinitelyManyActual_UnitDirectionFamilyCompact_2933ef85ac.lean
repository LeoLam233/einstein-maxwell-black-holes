import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-! A genuine measured unit-direction family is compact. The length
reader and the coordinate homeomorphisms are the original ones; the
ordinary coordinate unit sphere only parametrizes their compact pieces. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric
noncomputable section
set_option autoImplicit false

theorem the_actual_unit_direction_family_is_compact_from_its_own_measured_length_in_a_finite_physical_coordinate_cover
    {X T E I : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite I]
    (π : T → X) (C : I → Set X) (cc : ∀ i, IsCompact (C i))
    (cover : ∀ x, ∃ i, x ∈ C i)
    (g : ∀ i, (↥(C i) × E) ≃ₜ ↥(π ⁻¹' C i))
    (N : T → ℝ) (cn : ∀ i, Continuous (fun z : ↥(C i) × E => N (g i z).val))
    (positive : ∀ i (x : ↥(C i)) (v : E), v ≠ 0 → 0 < N (g i (x,v)).val)
    (homogeneous : ∀ i (x : ↥(C i)) (v : E) (a : ℝ),
      N (g i (x,a • v)).val = |a| * N (g i (x,v)).val) :
    IsCompact {t : T | N t = 1} := by
  classical
  let U := Metric.sphere (0 : E) 1
  have hU : IsCompact U := isCompact_sphere _ _
  let m (i : I) (z : ↥(C i) × ↥U) : T :=
    (g i (z.1,(N (g i (z.1,z.2.val)).val)⁻¹ • z.2.val)).val
  have hnorm (w : ↥U) : ‖w.val‖ = 1 := by
    simpa [U,Metric.mem_sphere,dist_zero_right] using w.property
  have hp (i : I) (z : ↥(C i) × ↥U) : 0 < N (g i (z.1,z.2.val)).val := by
    apply positive
    exact norm_ne_zero_iff.mp (by rw [hnorm z.2]; exact one_ne_zero)
  have hcont (i : I) : Continuous (m i) := by
    have k : Continuous (fun z : ↥(C i) × ↥U => (z.1,z.2.val)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hm : Continuous (fun z : ↥(C i) × ↥U => (N (g i (z.1,z.2.val)).val)⁻¹) :=
      ((cn i).comp k).inv₀ (fun z => (hp i z).ne')
    exact continuous_subtype_val.comp ((g i).continuous.comp
      (continuous_fst.prodMk (hm.smul (continuous_subtype_val.comp continuous_snd))))
  have hc (i : I) : IsCompact (range (m i)) := by
    letI : CompactSpace ↥(C i) := isCompact_iff_compactSpace.mp (cc i)
    letI : CompactSpace ↥U := isCompact_iff_compactSpace.mp hU
    exact isCompact_range (hcont i)
  have exactSet : {t : T | N t = 1} = ⋃ i, range (m i) := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,hi⟩ := cover (π t)
      let t' : ↥(π ⁻¹' C i) := ⟨t,hi⟩
      let z := (g i).symm t'
      have hr : g i (z.1,z.2) = t' := (g i).apply_symm_apply t'
      have hz : N (g i (z.1,z.2)).val = 1 := by rw [hr]; exact ht
      have hv : z.2 ≠ 0 := by
        intro hv0
        have h0 := homogeneous i z.1 z.2 0
        rw [zero_smul,abs_zero,zero_mul,← hv0,hz] at h0
        exact one_ne_zero h0
      have hn : 0 < ‖z.2‖ := norm_pos_iff.mpr hv
      let w : ↥U := ⟨‖z.2‖⁻¹ • z.2,by
        change dist (‖z.2‖⁻¹ • z.2) 0 = 1
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
          inv_mul_cancel₀ hn.ne']⟩
      have hnw : N (g i (z.1,w.val)).val = ‖z.2‖⁻¹ := by
        change N (g i (z.1,‖z.2‖⁻¹ • z.2)).val = _
        rw [homogeneous,hz,mul_one,abs_of_pos (inv_pos.mpr hn)]
      refine mem_iUnion.mpr ⟨i,⟨(z.1,w),?_⟩⟩
      change (g i (z.1,(N (g i (z.1,w.val)).val)⁻¹ • (‖z.2‖⁻¹ • z.2))).val = t
      rw [hnw,inv_inv,smul_smul,mul_inv_cancel₀ hn.ne',one_smul,hr]
    · intro ht
      obtain ⟨i,z,rfl⟩ := mem_iUnion.mp ht
      change N (g i (z.1,(N (g i (z.1,z.2.val)).val)⁻¹ • z.2.val)).val = 1
      rw [homogeneous,abs_of_pos (inv_pos.mpr (hp i z)),inv_mul_cancel₀ (hp i z).ne']
  rw [exactSet]
  exact isCompact_iUnion hc

#print axioms the_actual_unit_direction_family_is_compact_from_its_own_measured_length_in_a_finite_physical_coordinate_cover
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
