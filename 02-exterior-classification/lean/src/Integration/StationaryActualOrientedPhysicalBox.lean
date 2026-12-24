import integration_tod3.StationaryActualAffinePhysicalReceipts
import integration_tod3.StationaryActualSpatialReflection

/-! Choose the orientation of the true affine-time chart to agree
with the single original physical orientation, without changing T.
This is where the determinant sign is fixed, not by treating F or
its physical dual as an independent field. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

set_option maxHeartbeats 950000 in
theorem actual_orient_affine_physical_box (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside) :
    ∃ U : ActualAffinePhysicalBox H p,∀ x∈U.dom,
      0<o.sign p.val (U.coordinates x)*(actualChartJacobian U.coordinates x).det := by
  let q₀ := actualAxisRepack.symm (0,W.q)
  have qW : q₀∈W.dom := (actual_affineTimeCell_geometry W.q W.radius W.radius_pos).2.2.1
  let σ := o.sign p.val (W.coordinates q₀)
  let d := (actualChartJacobian W.coordinates q₀).det
  have sig : σ=1 ∨ σ= -1 := o.sign_unit p.val _ (W.chart_original_domain qW).1 (W.chart_original_domain qW).2
  have sd : σ≠0 := by rcases sig with e|e <;> rw [e] <;> norm_num
  have jd : d≠0 := isUnit_iff_ne_zero.mp (W.unit q₀ qW)
  let L : SpaceTimeModel≃L[ℝ] SpaceTimeModel :=
    if 0<σ*d then ContinuousLinearEquiv.refl ℝ SpaceTimeModel else spatialAxisReflection
  have Lt : L (eAxis 0)=eAxis 0 := by
    by_cases h : 0<σ*d
    · simp only [L,ite_eq_left h,ContinuousLinearEquiv.refl_apply]
    · simpa only [L,ite_eq_right h] using actual_spatialAxisReflection_axis0
  have L0 (x : SpaceTimeModel) : axisRead 0 (L x)=axisRead 0 x := by
    by_cases h : 0<σ*d
    · simp only [L,ite_eq_left h,ContinuousLinearEquiv.refl_apply]
    · simpa only [L,ite_eq_right h] using actual_spatialAxisReflection_time x
  let c := L.symm q₀
  let q := (actualAxisRepack c).2
  have cTime : (actualAxisRepack c).1=0 := by
    rw [actual_axisRepack_time,←L0 c]
    change axisRead 0 (L (L.symm q₀))=0
    rw [ContinuousLinearEquiv.apply_symm_apply,←actual_axisRepack_time]
    change (actualAxisRepack (actualAxisRepack.symm (0,W.q))).1=0
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have cRead : actualAxisRepack.symm (0,q)=c := by
    rw [←cTime]
    exact actualAxisRepack.symm_apply_apply c
  let S := L ⁻¹' W.dom
  have So : IsOpen S := W.dom_open.preimage L.continuous
  have cS : c∈S := by
    change L (L.symm q₀)∈W.dom
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  let f := fun y=>W.coordinates (L y)
  have fMap : MapsTo f S (actualOriginalCoordinateDomain H p.val) :=
    fun y hy=>W.chart_original_domain hy
  have fSmooth : ContDiffOn ℝ ∞ f S :=
    W.coordinates_smooth.comp L.contDiff.contDiffOn (fun _ h=>h)
  let G := fun y=>o.sign p.val (f y)*(actualChartJacobian f y).det
  have Gc : ContinuousOn G S :=
    ((o.continuous p.val).comp fSmooth.continuousOn fMap).mul
      (actualMatrix_det_contDiffOn S (actualChartJacobian f)
        (actual_chartJacobian_smoothOn f S So fSmooth)).continuousOn
  have fc : f c=W.coordinates q₀ := by
    change W.coordinates (L (L.symm q₀))=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have jq : DifferentiableAt ℝ W.coordinates q₀ :=
    ((W.coordinates_smooth q₀ qW).contDiffAt (W.dom_open.mem_nhds qW)).differentiableAt (by simp)
  have good : 0<G c := by
    change 0<o.sign p.val (f c)*(actualChartJacobian f c).det
    rw [fc]
    change 0<σ*(actualChartJacobian f c).det
    by_cases h : 0<σ*d
    · have l : L=ContinuousLinearEquiv.refl ℝ SpaceTimeModel := ite_eq_left h
      have ee : f=W.coordinates := by
        funext y
        change W.coordinates (L y)=_
        rw [l]
        rfl
      have cc : c=q₀ := by change L.symm q₀=_; rw [l]; rfl
      rw [ee,cc]
      exact h
    · have l : L=spatialAxisReflection := ite_eq_right h
      have eq : spatialAxisReflection c=q₀ := by
        rw [←l]
        exact L.apply_symm_apply q₀
      have ef : f=(fun x=>W.coordinates (spatialAxisReflection x)) := by
        funext y
        change W.coordinates (L y)=_
        rw [l]
      have jf : DifferentiableAt ℝ W.coordinates (spatialAxisReflection c) := by rwa [eq]
      rw [ef,actual_reflect_writtenJacobian W.coordinates c jf,eq]
      change 0<σ*(-d)
      rw [mul_neg]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (mul_ne_zero sd jd))
  let A := S ∩ G ⁻¹' Ioi 0
  have Ao : IsOpen A := Gc.isOpen_inter_preimage So isOpen_Ioi
  have cA : c∈A := ⟨cS,good⟩
  obtain ⟨r,rp,V⟩ := actual_affineProduct_small_cell q A Ao (cRead ▸ cA)
  let read := fun x=>W.read (L x)
  have nat (x : SpaceTimeModel) (hx : x∈actualAffineTimeCell q r) : L x∈W.dom :=
    (V hx).1
  have origin : read (actualAxisRepack.symm (0,q))=p := by
    rw [cRead]
    change W.read (L (L.symm q₀))=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact W.center
  have Lsm : ContMDiff STModel STModel ∞ L := contMDiff_iff_contDiff.mpr L.contDiff
  have bs : ContMDiffOn STModel STModel ∞ read (actualAffineTimeCell q r) :=
    W.smooth.comp Lsm.contMDiffOn nat
  let U : ActualAffinePhysicalBox H p :=
    { q := q, radius := r, radius_pos := rp, read := read, center := origin, smooth := bs
      physical := fun x hx=>W.physical (L x) (nat x hx)
      shift := fun x s=>by
        change (W.read (L (x+s • eAxis 0))).val=H.flow.eval s (W.read (L x)).val
        rw [map_add,map_smul,Lt,W.shift]
      unit := fun x hx=>isUnit_iff_ne_zero.mpr (fun e=>by
        have hP : 0<G x := (V hx).2
        change (actualChartJacobian f x).det=0 at e
        change 0<o.sign p.val (f x)*(actualChartJacobian f x).det at hP
        rw [e,mul_zero] at hP
        exact (lt_irrefl _ hP)) }
  exact ⟨U,fun x hx=>(V hx).2⟩

#print axioms actual_orient_affine_physical_box
end
end EMClassification.Tod3.ChartCovariance

