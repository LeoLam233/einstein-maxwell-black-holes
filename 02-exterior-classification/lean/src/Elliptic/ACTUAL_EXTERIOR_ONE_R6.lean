import TOD4_ORIGINAL_KILLING_COVECTOR
import TOD4_EXTERIOR_ONE_NATURAL_R3
import TOD4_ACTUAL_ORIENTATION_JACOBIAN_R3
import TOD4_LOCAL_ACTUAL_ELECTRIC_R3

/-! Actual exterior derivative of T♭. The definition in the chart
center is independent of that choice by the real chart covariance of d,
and gives the same Killing two-form used in the Komar computation. -/
namespace EMClassification.Tod4
open Filter Set Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

abbrev ActualCovector (M : Type*) [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] :=
  (y : M) → TVec y →L[ℝ] ℝ

def actualCovectorChart (A : ActualCovector M) (p : M) : ChartOne := fun z =>
  let e := extChartAt STModel p
  (A (e.symm z)).comp (mfderiv STModel STModel e.symm z)

theorem actualTransition_contDiffAt_two {p q y : M}
    (hp : y ∈ (extChartAt STModel p).source)
    (hq : y ∈ (extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    ContDiffAt ℝ 2 (f ∘ e.symm) (e y) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let W := e.target ∩ e.symm ⁻¹' f.source
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      (isOpen_extChartAt_source q)
  have hE : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel 2 e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hF : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 2 f f.source := by
    simpa only [f,extChartAt_source] using
      (contMDiffOn_extChartAt (I:=STModel) (x:=q) (n:=2))
  have hG : ContDiffOn ℝ 2 (f ∘ e.symm) W := contMDiffOn_iff_contDiffOn.mp
      (hF.comp (hE.mono (fun _ z => z.1)) (fun _ z => z.2))
  exact hG.contDiffAt (hW.mem_nhds ⟨e.map_source hp,by change e.symm (e y) ∈ f.source; rwa [e.left_inv hp]⟩)

theorem actualCovector_written_pull (A : ActualCovector M) {p q y : M}
    (hp : y ∈ (extChartAt STModel p).source) (hq : y ∈ (extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    actualCovectorChart A p =ᶠ[𝓝 (e y)] pullChartOne (f ∘ e.symm) (actualCovectorChart A q) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let W := e.target ∩ e.symm ⁻¹' f.source
  have hW : IsOpen W :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p)
      (isOpen_extChartAt_source q)
  have hEy : e y ∈ W := ⟨e.map_source hp,by change e.symm (e y) ∈ f.source; rwa [e.left_inv hp]⟩
  change actualCovectorChart A p =ᶠ[𝓝 (e y)] _
  filter_upwards [hW.mem_nhds hEy] with z hz
  let w := e.symm z
  have hw : w ∈ e.source := e.map_target hz.1
  have hw' : w ∈ f.source := hz.2
  have hZ : e w = z := e.right_inv hz.1
  have hR (u : SpaceTimeModel) :
      fderiv ℝ (f ∘ e.symm) z u =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) f w
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm z u) := by
    have h := actualTransitionJacobian_eval hw hw' u
    change fderiv ℝ (f ∘ e.symm) (e w) u =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) f w
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm (e w) u) at h
    rwa [hZ] at h
  apply ContinuousLinearMap.ext
  intro u
  change A w (mfderiv STModel STModel e.symm z u) =
    A (f.symm (f w)) (mfderiv STModel STModel f.symm (f w) (fderiv ℝ (f ∘ e.symm) z u))
  rw [f.left_inv hw']
  have hInv : mfderiv STModel STModel f.symm (f w) (fderiv ℝ (f ∘ e.symm) z u) =
      mfderiv STModel STModel e.symm z u :=
    (congrArg (fun v : SpaceTimeModel => mfderiv STModel STModel f.symm (f w) v) (hR u)).trans
      (physicalTangent_chart_right_inverse_at_source q w hw' _)
  exact congrArg (A w) hInv.symm

theorem actualExteriorOne_recharts (A : ActualCovector M) {p q y : M}
    (hp : y ∈ (extChartAt STModel p).source) (hq : y ∈ (extChartAt STModel q).source)
    (hA : DifferentiableAt ℝ (actualCovectorChart A q) (extChartAt STModel q y))
    (u v : SpaceTimeModel) :
    exteriorOneAt (actualCovectorChart A p) (extChartAt STModel p y) u v =
      exteriorOneAt (actualCovectorChart A q) (extChartAt STModel q y)
        (actualTransitionJacobian p q y u) (actualTransitionJacobian p q y v) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let P := f ∘ e.symm
  have hPy : P (e y) = f y := by change f (e.symm (e y)) = _; rw [e.left_inv hp]
  have hA' : DifferentiableAt ℝ (actualCovectorChart A q) (P (e y)) := hPy.symm ▸ hA
  rw [exteriorOneAt_of_germ _ _ _ (actualCovector_written_pull A hp hq),
    exteriorOneAt_pull P _ _ u v (actualTransition_contDiffAt_two hp hq) hA',hPy]
  rfl

def actualExteriorOne (A : ActualCovector M) : MetricField M := fun y =>
  let e := extChartAt STModel y
  let J : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel STModel e y
  let B := exteriorOneAt (actualCovectorChart A y) (e y)
  ∑ i : Ix4, ∑ j : Ix4, B (eAxis i) (eAxis j) •
    ((axisRead i).comp J).smulRight ((axisRead j).comp J)

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem actualExteriorOne_eval (A : ActualCovector M) (y : M) (u v : TVec y) :
    let e := extChartAt STModel y
    let J : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel STModel e y
    actualExteriorOne A y u v = exteriorOneAt (actualCovectorChart A y) (e y) (J u) (J v) := by
  let e := extChartAt STModel y
  let J : TVec y →L[ℝ] SpaceTimeModel := mfderiv STModel STModel e y
  let B := exteriorOneAt (actualCovectorChart A y) (e y)
  let U : SpaceTimeModel := J u
  let V : SpaceTimeModel := J v
  change actualExteriorOne A y u v = B U V
  calc
    _ = ∑ i : Ix4, ∑ j : Ix4, B (eAxis i) (eAxis j) * (U i * V j) := by
      simp only [actualExteriorOne,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      rfl
    _ = B (∑ i : Ix4, U i • eAxis i) (∑ j : Ix4, V j • eAxis j) := by
      simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sum_smul_eAxis,sum_smul_eAxis]

theorem actualExteriorOne_coord_receipt (A : ActualCovector M) (p : M)
    (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (hA : ∀ y : M, DifferentiableAt ℝ (actualCovectorChart A y) (extChartAt STModel y y)) (i j : Ix4) :
    coordTensor (actualExteriorOne A) p z i j =
      exteriorOneAt (actualCovectorChart A p) z (eAxis i) (eAxis j) := by
  let e := extChartAt STModel p
  let y := e.symm z
  have hp : y ∈ e.source := e.map_target hz
  have he : e y = z := e.right_inv hz
  have hq : y ∈ (extChartAt STModel y).source := mem_extChartAt_source y
  have h := actualExteriorOne_recharts A hp hq (hA y) (eAxis i) (eAxis j)
  have hJ (w : SpaceTimeModel) :
      actualTransitionJacobian p y y w =
        mfderiv STModel STModel (extChartAt STModel y) y (mfderiv STModel STModel e.symm z w) := by
    have h := actualTransitionJacobian_eval hp hq w
    change _ = mfderiv STModel STModel (extChartAt STModel y) y
      (mfderiv STModel STModel e.symm (e y) w) at h
    rwa [he] at h
  rw [he,hJ,hJ] at h
  change actualExteriorOne A y (mfderiv STModel STModel e.symm z (eAxis i))
    (mfderiv STModel STModel e.symm z (eAxis j)) = _
  rw [actualExteriorOne_eval]
  exact h.symm

theorem actualKillingTwo_is_exteriorOne
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (i j : Ix4) :
    coordTensor (actualExteriorOne (fun y => H.g y (H.T y))) p x i j =
      writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p) x i j := by
  let A : ActualCovector M := fun y => H.g y (H.T y)
  have hA (q : M) (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel q).target) :
      DifferentiableAt ℝ (actualCovectorChart A q) z :=
    actualPhysicalOneCoord_differentiable H H.g H.g_smooth q z hz
  have hA0 (q : M) :
      DifferentiableAt ℝ (actualCovectorChart A q) (extChartAt STModel q q) :=
    hA q _ ((extChartAt STModel q).map_source (mem_extChartAt_source q))
  change coordTensor (actualExteriorOne A) p x i j = _
  rw [actualExteriorOne_coord_receipt A p x hx hA0,exteriorOneAt_axis _ _ (hA p x hx)]
  have he (i : Ix4) : (fun y => actualCovectorChart A p y (eAxis i)) =ᶠ[𝓝 x]
      fun y => writtenKillingOne (coordTensor H.g p) (writtenGenerator H.flow p) y i := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with z hz
    exact (originalKillingOne_reads_sameChartCovector H p z hz i).symm
  unfold writtenKillingTwo dOne chartPartial
  rw [(he j).fderiv_eq,(he i).fderiv_eq]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualExteriorOne_recharts
#print axioms EMClassification.Tod4.actualExteriorOne_coord_receipt
#print axioms EMClassification.Tod4.actualKillingTwo_is_exteriorOne