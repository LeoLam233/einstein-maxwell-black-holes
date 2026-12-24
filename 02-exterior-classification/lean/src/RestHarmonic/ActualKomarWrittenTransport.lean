import integration_tod3.RestActualKomarSameADMClosedSphere
import integration_tod3.RestActualBornHarmonicPhysicalChart
import integration_tod3.StationaryActualBoxCorrectedClosure

/-! The same original corrected Komar form passes through the
harmonic inverse without changing its physical orientation or
adding an exact term. This identifies the form used in the
limiting surface flux with the globally closed original form. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_actual_Komar_time_exterior_pull
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (O : IsOpen V) (OΩ : IsOpen Ω) (F : ContDiffOn ℝ ∞ f V) (map : MapsTo f V Ω)
    (G : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (time : restActualKeepsStationaryTime f V) (x : SpaceTimeModel) (hx : x∈V) :
    restWrittenTimeExterior (actualCoordinatePull f g) x =
      actualCoordinatePull f (restWrittenTimeExterior g) x := by
  let a : WrittenCovector := fun y=>chartB g y (eAxis 0)
  have hxV := O.mem_nhds hx
  have fS := ((F x hx).contDiffAt hxV).of_le (show (2:WithTop ENat)≤∞ by simp)
  have hG : ContDiffOn ℝ ∞ (chartB g) Ω := actual_chartMetricCLM_smooth g Ω G
  have aD : DifferentiableAt ℝ a (f x) :=
    ((hG (f x) (map hx)).contDiffAt (OΩ.mem_nhds (map hx))).differentiableAt (by simp)
      |>.clm_apply (differentiableAt_const _)
  have tm (z : SpaceTimeModel) (hz : z∈V) :
      fderiv ℝ f z (eAxis 0)=eAxis 0 := by
    ext d
    have dF := ((F z hz).contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)
    change (fderiv ℝ f z (eAxis 0)) d=(eAxis 0) d
    rw [←actual_axis_jacobian f z dF d 0,time z hz d]
    rfl
  have E (i : Ix4) : (fun z=>writtenStationaryY (actualCoordinatePull f g) z i)=ᶠ[𝓝 x]
      (fun z=>sectionPullOne f a z (eAxis i)) := (O.eventually_mem hx).mono fun z hz=>
    actual_pull_time_lower g f (fun _=>eAxis 0) z
      (((F z hz).contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)) (tm z hz) i
  ext i j
  have H (i j : Ix4) : chartPartial (fun z=>writtenStationaryY (actualCoordinatePull f g) z j) x i=
      chartPartial (fun z=>sectionPullOne f a z (eAxis j)) x i := by
    unfold chartPartial
    rw [(E j).fderiv_eq]
  have R : (fun y l=>a y (eAxis l))=writtenStationaryY g := by
    funext y l
    exact chartB_axes g y 0 l
  have D := actual_exterior_covector_chart_pull a f x fS aD i j
  rw [R] at D
  change (chartPartial (fun z=>writtenStationaryY (actualCoordinatePull f g) z j) x i-
      chartPartial (fun z=>writtenStationaryY (actualCoordinatePull f g) z i) x j)=_
  rw [H,H]
  exact D

theorem RestActualSolvedHarmonicShear.corrected_Komar_retains_physical_pull
    {Ω V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields Ω}
    (B : RestActualSolvedHarmonicShear P V) (x : SpaceTimeModel) (hx : x∈V) :
    let C := B.toPhysicalChart
    restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation x =
    actualCoordinatePull B.inverseChart (restActualWrittenCorrectedKomarIm P.g P.F P.a P.b P.σ) x := by
  let f := B.inverseChart
  let g := actualCoordinatePull f P.g
  let F := actualCoordinatePull f P.F
  let K := restWrittenTimeExterior P.g
  let u := restWrittenSignedDual P.σ P.g K
  let v := restWrittenSignedDual P.σ P.g P.F
  have ka := rest_actual_Komar_time_exterior_pull P.g f V Ω B.isOpen P.isOpen B.inverseSmooth
    B.inverse_maps P.gSmooth B.time x hx
  have U : restWrittenSignedDual P.σ g (restWrittenTimeExterior g) x=actualCoordinatePull f u x := by
    have h := rest_actual_signed_Hodge_transfers_same_orientation P.g K f x P.σ
      (P.neg _ (B.inverse_maps hx)) (B.positive x hx)
    ext i j
    exact (congrArg (fun M : Mat=>P.σ*M i j)
      (actual_hodge_point_congr g (restWrittenTimeExterior g) (actualCoordinatePull f K) x ka)).trans
      (congrArg (fun M : Mat=>M i j) h)
  have Vv : restWrittenSignedDual P.σ g F x=actualCoordinatePull f v x :=
    rest_actual_signed_Hodge_transfers_same_orientation P.g P.F f x P.σ
      (P.neg _ (B.inverse_maps hx)) (B.positive x hx)
  have R (g F : Cov2) (a b : SpaceTimeModel→ℝ) (σ : ℝ) :
      restActualWrittenCorrectedKomarIm g F a b σ=
        correctedByTwo (restWrittenSignedDual σ g (restWrittenTimeExterior g))
          (scalarCov2 a (restWrittenSignedDual σ g F)) (scalarCov2 (fun z=> -b z) F) := by
    funext z
    ext i j
    simp only [restActualWrittenCorrectedKomarIm,correctedByTwo,scalarCov2,Matrix.of_apply]
    ring
  ext i j
  change restActualWrittenCorrectedKomarIm g F (P.a ∘ f) (P.b ∘ f) P.σ x i j=
    actualCoordinatePull f (restActualWrittenCorrectedKomarIm P.g P.F P.a P.b P.σ) x i j
  rw [R,R,actual_coordinatePull_corrected u v P.F P.a (fun z=> -P.b z) f x i j]
  change restWrittenSignedDual P.σ g (restWrittenTimeExterior g) x i j-
    2*(P.a (f x)*restWrittenSignedDual P.σ g F x i j+(-P.b (f x))*F x i j)=_
  rw [U,Vv]

theorem RestActualSolvedHarmonicShear.corrected_Komar_closed_from_old_physical
    {Ω V : Set SpaceTimeModel} {P : RestActualOriginalStationaryFields Ω}
    (B : RestActualSolvedHarmonicShear P V) (x : SpaceTimeModel) (hx : x∈V)
    (closed : let K := restActualWrittenCorrectedKomarIm P.g P.F P.a P.b P.σ
      ∀ i j k,exteriorDerivative K (B.inverseChart x) i j k=0) :
    let C := B.toPhysicalChart
    exteriorDerivative (restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation)
      x = 0 := by
  let C := B.toPhysicalChart
  let f := B.inverseChart
  let K := restActualWrittenCorrectedKomarIm P.g P.F P.a P.b P.σ
  let Q := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let y := f x
  have hy : y∈Ω := B.inverse_maps hx
  have bsm (a b : Ix4) : ContDiffOn ℝ ∞ (fun z=>restWrittenTimeExterior P.g z a b) Ω :=
    (actual_chartPartial_smoothCoefficients _ Ω P.isOpen (P.gSmooth 0 b) a).sub
      (actual_chartPartial_smoothCoefficients _ Ω P.isOpen (P.gSmooth 0 a) b)
  have J : MetricJetAt K y := by
    intro i j
    have a := ((P.aSmooth y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have b := ((P.bSmooth y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have F := ((P.FSmooth i j y hy).contDiffAt (P.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have G := (actual_hodge_chartSlot_differentiable P.g P.F Ω P.isOpen P.gSmooth P.FSmooth
      P.neg y hy i j).const_mul P.σ
    have U := (actual_hodge_chartSlot_differentiable P.g (restWrittenTimeExterior P.g) Ω P.isOpen
      P.gSmooth bsm P.neg y hy i j).const_mul P.σ
    exact U.sub (((a.mul G).sub (b.mul F)).const_mul 2)
  have altStar (D : Cov2) (i j : Ix4) :
      restWrittenSignedDual P.σ P.g D y i j= -restWrittenSignedDual P.σ P.g D y j i := by
    change P.σ*hodgeTwo P.g D y i j= -(P.σ*hodgeTwo P.g D y j i)
    rw [show hodgeTwo P.g D y i j= -hodgeTwo P.g D y j i from
      congrArg (fun X : Mat=>X j i) (actual_hodge_chartMatrix_skew P.g D y),mul_neg]
  have A : (K y).transpose= -K y := by
    ext i j
    have E : P.F y j i= -P.F y i j := congrArg (fun Z : Mat=>Z i j) (P.alt y hy)
    change restWrittenSignedDual P.σ P.g (restWrittenTimeExterior P.g) y j i-
      2*(P.a y*restWrittenSignedDual P.σ P.g P.F y j i-P.b y*P.F y j i)=
        -(restWrittenSignedDual P.σ P.g (restWrittenTimeExterior P.g) y i j-
      2*(P.a y*restWrittenSignedDual P.σ P.g P.F y i j-P.b y*P.F y i j))
    rw [altStar (restWrittenTimeExterior P.g) j i,altStar P.F j i,E]
    ring
  have S := ((B.inverseSmooth x hx).contDiffAt (B.isOpen.mem_nhds hx)).of_le
    (show (2:WithTop ENat)≤∞ by simp)
  have R : ∀ᶠ z in 𝓝 x,Q z=actualCoordinatePull f K z :=
    (B.isOpen.eventually_mem hx).mono (fun z hz=>B.corrected_Komar_retains_physical_pull z hz)
  funext i j k
  exact actual_closed_pull_coordinate_germ Q K f x S J A R closed i j k

#print axioms rest_actual_Komar_time_exterior_pull
#print axioms RestActualSolvedHarmonicShear.corrected_Komar_retains_physical_pull
#print axioms RestActualSolvedHarmonicShear.corrected_Komar_closed_from_old_physical
end
end EMClassification.Tod3.RestHarmonic
