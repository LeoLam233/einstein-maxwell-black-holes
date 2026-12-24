import C30RSeatSpin.OriginalPhysicalTheSameCompactPositiveCylindricalLimitPaysUniformBoundsForTheActualScaledMetricAndItsInverseR4
import C30RTod5TheTrueScaledAmbientRowsAndItsOwnThirdHeightJetPayTheEntireSameInducedScalarCurvatureR3

/-! The genuine degenerate final graph pressure is not an additional
boundary estimate. In the true fixed-angle writer the original
time shear has degree one. Its time cofactor is the determinant
of the very same positive intrinsic cylinder. The original ambient
Lorentz limit bounds the determinant above and the inverse slots,
so the actual graph pressure stays positive uniformly. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 StationaryRicci SpinClifford
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

private abbrev Mat₄ := Matrix Ix4 Ix4 ℝ

private def physicalAmbientInverseAndDetSize (A : Mat₄) : ℝ :=
  |A.det|+∑i : Ix4,∑j : Ix4,|A⁻¹ i j|

private theorem physicalAmbientInverseAndDetSize_nonneg (A : Mat₄) : 0≤physicalAmbientInverseAndDetSize A := by
  unfold physicalAmbientInverseAndDetSize
  positivity

private theorem physicalAmbientInverseAndDetSize_ge_inverse (A : Mat₄) (i j : Ix4) :
    |A⁻¹ i j|≤physicalAmbientInverseAndDetSize A := by
  calc
    |A⁻¹ i j|≤∑k : Ix4,|A⁻¹ i k| :=
      Finset.single_le_sum (f:=fun k : Ix4=>|A⁻¹ i k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    _≤∑a : Ix4,∑k : Ix4,|A⁻¹ a k| :=
      Finset.single_le_sum (f:=fun a : Ix4=>∑k : Ix4,|A⁻¹ a k|)
        (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (Finset.mem_univ i)
    _≤physicalAmbientInverseAndDetSize A := le_add_of_nonneg_left (abs_nonneg _)

private theorem physicalAmbientInverseAndDetSize_continuousAt (A : Mat₄) (an : A.det≠0) :
    ContinuousAt physicalAmbientInverseAndDetSize A := by
  have inv : ContinuousAt (fun M : Mat₄=>M⁻¹) A := by
    apply continuousAt_matrix_inv
    have R : (Ring.inverse : ℝ→ℝ)=(fun x=>x⁻¹) := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [R]
    exact continuousAt_inv₀ an
  have slot (i j : Ix4) : Continuous (fun M : Mat₄=>M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have det : Continuous (Matrix.det : Mat₄→ℝ) := continuous_id.matrix_det
  have mass : Continuous (fun M : Mat₄=>∑i : Ix4,∑j : Ix4,|M i j|) :=
    continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>(slot i j).abs))
  exact det.continuousAt.abs.add (mass.continuousAt.comp inv)

theorem the_same_true_ambient_matrix_and_its_sheared_induced_metric_pay_the_positive_pressure_from_their_own_determinants
    (G : Mat₄) (s : Ix3→ℝ) (dn : G.det<0) (B c : ℝ) (Bp : 0<B)
    (hB : -G.det≤B) (hc : 0<c) (hd : c≤(actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric G s)).det) :
    IsUnit G.det ∧ c/B≤ -((actualFillingGraphShearedMetric G s)⁻¹) 0 0 := by
  let K := actualFillingGraphShearedMetric G s
  let h := actualFillingAdaptedSpatialMetric K
  have u : IsUnit G.det := isUnit_iff_ne_zero.mpr dn.ne
  have de : K.det=G.det := (actualFilling_graph_shear_pressure_no_rescale G s u).1
  have hu : IsUnit K.det := de.symm ▸ u
  have inv : h.det=K⁻¹ 0 0*G.det := (actualFilling_adapted_spatial_det_same_pressure K hu).trans (by rw [de])
  have dn' : 0< -G.det := neg_pos.mpr dn
  have eq : -(K⁻¹ 0 0)=h.det/(-G.det) := by
    apply (eq_div_iff dn'.ne').2
    rw [neg_mul_neg,inv]
  refine ⟨u,?_⟩
  change c/B≤ -(K⁻¹ 0 0)
  rw [eq]
  exact (div_le_div_of_nonneg_right hd Bp.le).trans
    (div_le_div_of_nonneg_left (hc.le.trans hd) dn' hB)

theorem the_actual_negative_ambient_and_positive_cylindrical_limits_give_one_purely_original_uniform_inverse_and_graph_pressure
    {Y I : Type*} [TopologicalSpace Y]
    (K : Set Y) (Kc : IsCompact K) (l : Filter I)
    (G : I→Y→Mat₄) (G₀ : Y→Mat₄) (s : I→Y→Ix3→ℝ)
    (h₀ : Y→Matrix Ix3 Ix3 ℝ)
    (gc : ContinuousOn G₀ K) (gn : ∀x∈K,(G₀ x).det<0)
    (hc : ContinuousOn h₀ K) (hp : ∀x∈K,0<(h₀ x).det)
    (glim : TendstoUniformlyOn G G₀ l K)
    (sy : ∀ᶠ n in l,∀x∈K,(G n x).transpose=G n x) :
    let h := fun n x=>actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G n x) (s n x))
    TendstoUniformlyOn h h₀ l K →
    ∃B p₀ : ℝ,0≤B ∧ 0<p₀ ∧ ∀ᶠ n in l,∀x∈K,
      IsUnit (G n x).det ∧ (G n x).transpose=G n x ∧
      (∀i j,|(G n x)⁻¹ i j|≤B) ∧
      p₀≤ -((actualFillingGraphShearedMetric (G n x) (s n x))⁻¹) 0 0 := by
  intro h hlim
  by_cases Kn : K.Nonempty
  · have nc : ContinuousOn (fun x=>physicalAmbientInverseAndDetSize (G₀ x)) K := by
      intro x hx
      exact (physicalAmbientInverseAndDetSize_continuousAt _ (gn x hx).ne).comp_continuousWithinAt (gc x hx)
    obtain ⟨x₀,hx₀,hmax⟩ := Kc.exists_isMaxOn Kn nc
    let B := physicalAmbientInverseAndDetSize (G₀ x₀)+1
    have Bp : 0<B := add_pos_of_nonneg_of_pos (physicalAmbientInverseAndDetSize_nonneg _) one_pos
    let U : Set Mat₄ := {A | A.det<0 ∧ physicalAmbientInverseAndDetSize A<B}
    have Ud : Continuous (Matrix.det : Mat₄→ℝ) := continuous_id.matrix_det
    have Uo : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr
      intro A hA
      change A.det<0 ∧ physicalAmbientInverseAndDetSize A<B at hA
      have lower : ∀ᶠ D : Mat₄ in 𝓝 A,D.det<0 := Ud.continuousAt (Iio_mem_nhds hA.1)
      have upper : ∀ᶠ D : Mat₄ in 𝓝 A,physicalAmbientInverseAndDetSize D<B :=
        (physicalAmbientInverseAndDetSize_continuousAt _ hA.1.ne) (Iio_mem_nhds hA.2)
      exact lower.and upper
    have into : G₀ '' K⊆U := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨gn x hx,(hmax hx).trans_lt (lt_add_of_pos_right _ one_pos)⟩
    obtain ⟨V,Vu,_,room⟩:=lebesgue_number_of_compact_open (Kc.image_of_continuousOn gc) Uo into
    obtain ⟨_,c,_,cp,small⟩:=
      the_same_actual_compact_positive_cylinder_limit_supplies_uniform_original_metric_and_inverse_slots_on_every_late_scaled_window
        K Kc l h h₀ hc hp hlim
    refine ⟨B,c/B,Bp.le,div_pos cp Bp,?_⟩
    filter_upwards [glim V Vu,small,sy] with n mv hl hs
    intro x hx
    have roomG : G n x∈U := room (G₀ x) ⟨x,hx,rfl⟩ (mv x hx)
    have Gneg : (G n x).det<0 := roomG.1
    have up : -(G n x).det≤B := by
      rw [←abs_of_neg Gneg]
      exact (le_add_of_nonneg_right (Finset.sum_nonneg
        (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)))).trans roomG.2.le
    obtain ⟨Gunit,press⟩ :=
      the_same_true_ambient_matrix_and_its_sheared_induced_metric_pay_the_positive_pressure_from_their_own_determinants
        (G n x) (s n x) Gneg B c Bp up cp (hl x hx).1
    exact ⟨Gunit,hs x hx,fun i j=>(physicalAmbientInverseAndDetSize_ge_inverse _ i j).trans roomG.2.le,press⟩
  · exact ⟨1,1,zero_le_one,one_pos,Filter.Eventually.of_forall (fun _ x hx=>(Kn ⟨x,hx⟩).elim)⟩

#print axioms the_actual_negative_ambient_and_positive_cylindrical_limits_give_one_purely_original_uniform_inverse_and_graph_pressure
end
end EMClassification.Tod3.C30RSeatFlux
