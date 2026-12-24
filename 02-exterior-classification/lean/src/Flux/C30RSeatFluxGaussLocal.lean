import _native_ldh_flux_15.C30RSeatFluxGaussClock

/-!
An original Gauss slot at a nearby point may have been obtained from
a different genuine Ernst room. The true spatial Jacobian takes its
chosen orthonormal frame to the fixed room. Its four defect norms
are then a single continuous function of the fixed physical
metric and tensors. Only the actual open germ of that room is
used, not an extension to the rest of its orbit chart.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "GMat" => Matrix Ix3 Ix3 ℝ
set_option maxHeartbeats 0

theorem actual_Gauss_one_true_physical_coordinate_change_transfers_every_chosen_slot_to_the_same_fixed_covariant_defect_without_choosing_a_frame_germ
    (S : ActualPairSlot) (h k Ω h₀ k₀ Ω₀ J L : GMat) (e b e₀ b₀ : V3)
    (hU : IsUnit h.det)
    (hg : h₀=J.transpose*h*J) (kg : k₀=J.transpose*k*J)
    (Og : Ω₀=J.transpose*Ω*J) (eg : e₀=J.transpose.mulVec e) (bg : b₀=J.transpose.mulVec b)
    (gram : L.transpose*h₀*L=1) (skew : Ω.transpose= -Ω)
    (ks : S.K₂=matrixSq (L.transpose*k₀*L))
    (es : S.E₁=L.transpose.mulVec e₀) (bs : S.B₁=L.transpose.mulVec b₀)
    (cs : S.c=horizontalCurvatureDensityRead 1 (L.transpose*Ω₀*L)) :
    defectQuadratic S=actualGaussCovariantDefect h k e b Ω := by
  let B:=J*L
  have cong (A A₀ : GMat) (same : A₀=J.transpose*A*J) :
      B.transpose*A*B=L.transpose*A₀*L := by
    rw [same]; simp only [B,Matrix.transpose_mul,Matrix.mul_assoc]
  have cov (a a₀ : V3) (same : a₀=J.transpose.mulVec a) :
      B.transpose.mulVec a=L.transpose.mulVec a₀ := by
    rw [same]; simp only [B,Matrix.transpose_mul,Matrix.mulVec_mulVec]
  exact actual_Gauss_defect_is_the_same_original_shape_two_electromagnetic_and_curvature_norms_without_any_frame_choices
    S h B k Ω e b hU ((cong h h₀ hg).trans gram) skew
    (ks.trans (congrArg matrixSq (cong k k₀ kg).symm)) (es.trans (cov e e₀ eg).symm)
    (bs.trans (cov b b₀ bg).symm)
    (cs.trans (congrArg (horizontalCurvatureDensityRead 1) (cong Ω Ω₀ Og).symm))

theorem actual_Gauss_the_same_ordinary_atlas_controls_the_global_weight_from_all_its_original_potential_lapse_and_mass_centers
    {X : Type*} [TopologicalSpace X] (A : ActualSpatialMetricAtlas X) (S : X→ActualPairSlot)
    (h : ∀ q,let e:=A.chart q; let y:=e q
      ContinuousAt ((fun x=>(S x).p)∘e.symm) y ∧
      ContinuousAt ((fun x=>(S x).n)∘e.symm) y ∧
      ContinuousAt ((fun x=>(S x).m)∘e.symm) y) :
    Continuous (fun x=>commonDefectWeight (S x)) := by
  have ofRead (F : X→ℝ) (read : ∀q,let e:=A.chart q; ContinuousAt (F∘e.symm) (e q)) :
      Continuous F := by
    rw [continuous_iff_continuousAt]
    intro q
    let e := A.chart q
    have qE : q∈e.source := A.memSource q
    have c : ContinuousAt e q := e.continuousOn.continuousAt (e.open_source.mem_nhds qE)
    apply ((read q).comp c).congr
    filter_upwards [e.open_source.eventually_mem qE] with x xe
    change F (e.symm (e x))=F x
    rw [e.left_inv xe]
  exact actual_paired_coercivity_weight_is_continuous_from_the_same_slot_native_potential_lapse_and_mass
    S (ofRead _ (fun q=>(h q).1)) (ofRead _ (fun q=>(h q).2.1)) (ofRead _ (fun q=>(h q).2.2))

theorem actual_Gauss_the_same_original_measured_defect_and_its_coercivity_are_continuous_from_only_the_local_physical_rooms_about_their_own_marked_points
    {X : Type*} [TopologicalSpace X] (A : ActualSpatialMetricAtlas X) (S : X→ActualPairSlot)
    (slot : ∀ q,let e:=A.chart q; let y:=e q
      ContinuousAt ((fun x=>(S x).p)∘e.symm) y ∧
      ContinuousAt ((fun x=>(S x).n)∘e.symm) y ∧
      ContinuousAt ((fun x=>(S x).m)∘e.symm) y)
    (geometry : ∀ q,let e:=A.chart q;∃ (V : Set SpaceModel) (K Ω : SpaceModel→GMat) (E B : SpaceModel→V3),
      IsOpen V ∧ e q∈V ∧ V⊆e.target ∧
      (∀ y∈V,IsUnit (A.metric q y).det) ∧
      (∀ i j,ContDiffOn ℝ ∞ (fun y=>K y i j) V) ∧
      (∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) V) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) V) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun y=>B y i) V) ∧
      ∀ y∈V,defectQuadratic (S (e.symm y))=actualGaussCovariantDefect (A.metric q y) (K y) (E y) (B y) (Ω y)) :
    Continuous (fun q=>defectQuadratic (S q)) ∧ Continuous (fun q=>commonDefectWeight (S q)) := by
  refine ⟨?_,actual_Gauss_the_same_ordinary_atlas_controls_the_global_weight_from_all_its_original_potential_lapse_and_mass_centers A S slot⟩
  rw [continuous_iff_continuousAt]
  intro q
  let e:=A.chart q
  have qe : q∈e.source := A.memSource q
  have chartC : ContinuousAt e q := e.continuousOn.continuousAt (e.open_source.mem_nhds qe)
  obtain ⟨V,K,Ω,E,B,vo,yv,vt,inv,ks,os,es,bs,r⟩:=geometry q
  let g:=fun y=>actualGaussCovariantDefect (A.metric q y) (K y) (E y) (B y) (Ω y)
  have gC : ContDiffOn ℝ ∞ g V :=
    actual_Gauss_the_native_covariant_defect_scalar_is_smooth_on_its_true_positive_Gram_room
      V (A.metric q) K Ω E B (fun i j=>(A.metricSmooth q i j).mono vt) inv ks os es bs
  have ca : ContinuousAt (g∘e) q := (gC.continuousOn.continuousAt (vo.mem_nhds yv)).comp chartC
  have ev : ∀ᶠ x in 𝓝 q,e x∈V := chartC (vo.eventually_mem yv)
  apply ca.congr
  filter_upwards [e.open_source.eventually_mem qe,ev] with x xe xv
  have hx := r (e x) xv
  rw [e.left_inv xe] at hx
  exact hx.symm

#print axioms actual_Gauss_one_true_physical_coordinate_change_transfers_every_chosen_slot_to_the_same_fixed_covariant_defect_without_choosing_a_frame_germ
#print axioms actual_Gauss_the_same_original_measured_defect_and_its_coercivity_are_continuous_from_only_the_local_physical_rooms_about_their_own_marked_points
end
end EMClassification.Tod3.SpinEnd

