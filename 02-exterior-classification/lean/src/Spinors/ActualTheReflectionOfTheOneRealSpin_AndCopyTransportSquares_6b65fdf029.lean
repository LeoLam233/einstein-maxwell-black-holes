import integration_tod3.SpinActualReflectedMetricFacts
import integration_tod3.SpinActualReflectionTransportSquare
import integration_tod3.RestActualLapseStrictGlobal

/-! Transport the scalar amplitude and the original E₊ covector through the
one actual reflecting isometry. Neither a spin lift of the reflection nor a
Maxwell field on the copy is part of the statement. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9950000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M} {ρ : M≃ₜ M}

theorem ActualNativeSpatialIsometry.actual_reflected_scalar_amplitude_pays_the_same_original_and_copy_native_transport_squares
    (H : ActualNativeSpatialIsometry A ρ) (inv : ∀ x,ρ (ρ x)=x)
    (sym : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (f : M→ℝ) (fs : restActualSpatialWrittenSmooth A f)
    (p q x : M) (px : x∈(A.chart p).source) (qx : ρ x∈(A.chart q).source)
    (E : Tangent) :
    let e := A.chart p
    let c := A.chart q
    let y := e x
    let z := c (ρ x)
    let T := e ∘ ρ ∘ c.symm
    let W := actualNativeReflectedFrameMap (A.metric q) (A.metric p) T z
    let d := actualNativeFrameD (A.metric p) ((f ∘ ρ) ∘ e.symm) y
    let d' := actualNativeFrameD (A.metric q) (f ∘ c.symm) z
    DifferentiableAt ℝ ((f ∘ ρ) ∘ e.symm) y ∧
      sq3 d=sq3 d' ∧ sq3 ((2:ℝ) • d-f (ρ x) • E)=sq3 ((2:ℝ) • d'-f (ρ x) • W.transpose.mulVec E) := by
  intro e c y z T W d d'
  let S := c ∘ ρ ∘ e.symm
  let w := (f ∘ ρ) ∘ e.symm
  let u := f ∘ c.symm
  have qz : z∈c.target := c.map_source qx
  have py : y∈e.target := e.map_source px
  have Sy : S y=z := by
    change c (ρ (e.symm (e x)))=c (ρ x)
    rw [e.left_inv px]
  have Tz : T z=y := by
    change e (ρ (c.symm (c (ρ x))))=e x
    rw [c.left_inv qx,inv x]
  have qxx : ρ (ρ x)∈e.source := by rw [inv x]; exact px
  have Su : y∈A.isometryWrittenOverlap ρ p q := by
    refine ⟨py,?_⟩
    change ρ (e.symm (e x))∈c.source
    rwa [e.left_inv px]
  have Tu : z∈A.isometryWrittenOverlap ρ q p := by
    refine ⟨qz,?_⟩
    change ρ (c.symm (c (ρ x)))∈e.source
    rwa [c.left_inv qx]
  have loc : w=ᶠ[𝓝 y] u ∘ S := by
    filter_upwards [(A.isometryWrittenOverlap_open ρ p q).eventually_mem Su] with a ha
    change f (ρ (e.symm a))=f (c.symm (c (ρ (e.symm a))))
    have h : ρ (e.symm a)∈c.source := ha.2
    exact (congrArg f (c.left_inv h)).symm
  have sw : DifferentiableAt ℝ S y := H.actual_written_regular p q x px qx
  have ud : DifferentiableAt ℝ u z :=
    (((fs q) z qz).contDiffAt (c.open_target.mem_nhds qz)).differentiableAt (by simp)
  have wd : DifferentiableAt ℝ w y :=
    ((show DifferentiableAt ℝ u (S y) from Sy.symm ▸ ud).comp y sw).congr_of_eventuallyEq loc
  have rev : u=ᶠ[𝓝 z] w ∘ T := by
    filter_upwards [(A.isometryWrittenOverlap_open ρ q p).eventually_mem Tu] with a ha
    change f (c.symm a)=f (ρ (e.symm (e (ρ (c.symm a)))))
    have h : ρ (c.symm a)∈e.source := ha.2
    calc
      f (c.symm a)=f (ρ (ρ (c.symm a))) := (congrArg f (inv (c.symm a))).symm
      _=f (ρ (e.symm (e (ρ (c.symm a))))) :=
        (congrArg (f ∘ ρ) (e.left_inv h)).symm
  have grad : d'=actualNativeFrameD (A.metric q) (w ∘ T) z := by
    change actualNativeFrameD (A.metric q) u z=_
    unfold actualNativeFrameD normCutSpatialPartial
    rw [rev.fderiv_eq]
  have val : w (T z)=f (ρ x) := by
    rw [Tz]
    change f (ρ (e.symm (e x)))=f (ρ x)
    rw [e.left_inv px]
  have trD : DifferentiableAt ℝ T z := H.actual_written_regular q p (ρ x) qx qxx
  have wD : DifferentiableAt ℝ w (T z) := Tz.symm ▸ wd
  have gm : A.metric q z=actualNativeSpatialMetricPull (A.metric p) T z :=
    H.chartMetric q p (ρ x) qx qxx
  have sy : ∀ i j,A.metric p (T z) i j=A.metric p (T z) j i := by
    rw [Tz]
    exact sym p y py
  have po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (T z)) v := by
    rw [Tz]
    exact pos p y py
  have g := actual_native_gradient_square_same_under_physical_isometry
    (A.metric q) (A.metric p) T w z trD wD (sym q z qz) sy (pos q z qz) po gm
  have tr := (actual_native_reflection_gradient_and_same_transport_pair
    (A.metric q) (A.metric p) T w z trD wD (sym q z qz) sy (pos q z qz) po gm).2.2 E
  change sq3 (actualNativeFrameD (A.metric q) (w ∘ T) z)=
    sq3 (actualNativeFrameD (A.metric p) w (T z)) at g
  change sq3 ((2:ℝ) • actualNativeFrameD (A.metric q) (w ∘ T) z-w (T z) • W.transpose.mulVec E)=
    sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) w (T z)-w (T z) • E) at tr
  rw [←grad,Tz] at g
  rw [←grad,val,Tz] at tr
  exact ⟨wd,g.symm,tr.symm⟩

#print axioms ActualNativeSpatialIsometry.actual_reflected_scalar_amplitude_pays_the_same_original_and_copy_native_transport_squares
end
end EMClassification.Tod3.SpinClifford
