import C30RSeatSpin.OriginalPhysicalTheSameMeasuredSpinCoframeFixesTheActualInwardCyclicHandAcrossTheFiniteComparisonChartR2
import C30RSeatSpin.OriginalPhysicalInwardFieldsNeedOnlyTheirLiteralAtPointReadingInTheSameSignedRoomR3
import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98

namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Matrix Tod4 SpinClifford RestHarmonic ChartCovariance PairedGeometry SwitchedFlux Recovery
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

/-! Once the signed room is registered at the original positive
centers, metric/object covariance passes the full original physical
registration consumed by the zero-face lemma.  There is no second
choice of an electromagnetic field in the native overlap. -/

set_option maxRecDepth 6600 in
theorem the_same_center_registered_signed_inward_seed_reads_all_of_its_actual_overlap_Gauss_slots
    (U : Set M) (uo : IsOpen U) [Nonempty U]
    (t : M→ℝ) (E Z : RestActualSpatialDivergenceField (A.restrictOpen U uo))
    (F : ActualC30RMarkedSpinLift A) (hand : M→ℝ)
    (unit : ∀p,hand p=1 ∨ hand p= -1)
    (mark : ∀p y,y∈(A.chart p).target→
      F.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y))
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p : M) (W : Set SpaceModel) (wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (B Ω : SpatialCov2) (b : SpaceModel→Tangent)
    (alt : ∀z∈W,∀i j,B z i j= -B z j i)
    (seed : ActualFixedOriginalPhysicalInwardRoomSeed A U uo t E Z p)
    (sw : seed.W=W) (st : seed.t₀=T₀)
    (sb : seed.E₀=fun z i=>hand p*restActualSpatialCyclicDensity (B z) i/
      actualHorizontalChartDensity (A.metric p) z)
    (sz : seed.Z₀=fun z=>(A.metric p z)⁻¹ *ᵥ (Ω z *ᵥ ((A.metric p z)⁻¹ *ᵥ b z))) :
    let C := A.restrictOpen U uo
    ∀ u : U,∀ y,y∈(C.chart u).target→
      let f := A.transition u.val p
      let L := actualSpatialJacobian f y
      (A.chart u.val).symm y∈(A.chart p).source→f y∈W→
      let k := C.metric u y
      T₀ (f y)=t ((C.chart u).symm y).val ∧
      (∃ ε₀ : ℝ,ε₀*L.det=hand p*|L.det| ∧
        ∀ i,E.vector u y i=ε₀*restActualSpatialCyclicDensity (L.transpose*B (f y)*L) i/
          actualHorizontalChartDensity (C.metric u) y) ∧
      (Z.vector u y).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω (f y)*L) *ᵥ (k⁻¹ *ᵥ (L.transpose *ᵥ b (f y)))) := by
  intro C u y hy f L xp yw k
  let q := (C.chart u).symm y
  let z := f y
  let h := A.metric p z
  have qA : q.val=(A.chart u.val).symm y := A.restrictOpenChart_inv_apply U uo u y hy
  have qU : q∈(C.chart u).source := (C.chart u).map_target hy
  have qu : q.val∈(A.chart u.val).source := A.restrictOpenChart_mem_ambient U uo u q qU
  have qp : q.val∈(A.chart p).source := qA.symm ▸ xp
  have yq : C.chart u q=y := (C.chart u).right_inv hy
  have yA : A.chart u.val q.val=y :=
    (A.restrictOpenChart_apply U uo u q).symm.trans yq
  have za : A.chart p q.val=z := congrArg (A.chart p) qA
  have H : k=L.transpose*h*L := by
    have ha := A.metricTransition u.val p q.val ⟨qu,qp⟩
    change A.metric u.val (A.chart u.val q.val)=
      (actualSpatialJacobian f (A.chart u.val q.val)).transpose*A.metric p (f (A.chart u.val q.val))*
        (actualSpatialJacobian f (A.chart u.val q.val)) at ha
    rw [show f (A.chart u.val q.val)=A.chart p q.val from A.transition_reads qu,yA,za] at ha
    exact ha
  obtain ⟨lu,os⟩ :=
    the_same_measured_spin_coframes_fix_the_actual_chart_determinant_hand_for_the_inward_cyclic_current
      F hand unit mark sym pos u.val p q.val qu qp
  have lu' : IsUnit L.det := by rwa [yA] at lu
  have os' : hand u.val*L.det=hand p*|L.det| := by rwa [yA] at os
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr (A.metricPositive p z (wt yw)).ne'
  have yw₀ : f y∈seed.W := sw.symm ▸ yw
  obtain ⟨tr,er,zr⟩ := seed.samePhysical u y hy xp yw₀
  rw [st] at tr
  change L⁻¹ *ᵥ seed.E₀ z=(E.vector u y).ofLp at er
  change L⁻¹ *ᵥ seed.Z₀ z=(Z.vector u y).ofLp at zr
  rw [sb] at er
  rw [sz] at zr
  let E₀ := fun i=>hand p*restActualSpatialCyclicDensity (B z) i/Real.sqrt h.det
  let E₁ := fun i=>hand u.val*restActualSpatialCyclicDensity (L.transpose*B z*L) i/Real.sqrt k.det
  have ep : L *ᵥ E₁=E₀ := by
    change L *ᵥ (fun i=>hand u.val*restActualSpatialCyclicDensity (L.transpose*B z*L) i/Real.sqrt k.det)=E₀
    rw [H]
    exact rest_actual_oriented_spatial_cyclic_true_vector_coordinates h (B z) L _ _
      (A.metricPositive p z (wt yw)) lu' os' (alt z yw)
  have e₁ : (E.vector u y).ofLp=E₁ := by
    change L⁻¹ *ᵥ E₀=(E.vector u y).ofLp at er
    rw [←er,←ep,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ lu',Matrix.one_mulVec]
  let v := k⁻¹ *ᵥ (L.transpose *ᵥ b z)
  let Z₁ := k⁻¹ *ᵥ ((L.transpose*Ω z*L) *ᵥ v)
  let Z₀ := h⁻¹ *ᵥ (Ω z *ᵥ (h⁻¹ *ᵥ b z))
  have zv : L *ᵥ v=h⁻¹ *ᵥ b z :=
    rest_mass_spatial_raising_same_Gram_recharts h k L hu lu' H (b z)
  have ztwo : (L.transpose*Ω z*L) *ᵥ v=L.transpose *ᵥ (Ω z *ᵥ (h⁻¹ *ᵥ b z)) := by
    rw [←zv]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have zp : L *ᵥ Z₁=Z₀ := by
    change L *ᵥ (k⁻¹ *ᵥ ((L.transpose*Ω z*L) *ᵥ v))=_
    rw [ztwo]
    exact rest_mass_spatial_raising_same_Gram_recharts h k L hu lu' H (Ω z *ᵥ (h⁻¹ *ᵥ b z))
  have z₁ : (Z.vector u y).ofLp=Z₁ := by
    change L⁻¹ *ᵥ Z₀=(Z.vector u y).ofLp at zr
    rw [←zr,←zp,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ lu',Matrix.one_mulVec]
  exact ⟨tr,⟨hand u.val,os',fun i=>congrFun e₁ i⟩,z₁⟩

#print axioms the_same_center_registered_signed_inward_seed_reads_all_of_its_actual_overlap_Gauss_slots

end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
