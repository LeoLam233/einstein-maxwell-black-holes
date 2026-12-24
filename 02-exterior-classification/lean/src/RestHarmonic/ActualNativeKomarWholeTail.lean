import integration_tod3.RestActualNativeKomarExactTail
import integration_tod3.RestActualStationaryChartBook
import integration_tod3.RestActualExteriorSphericalStokes

/-! The cofinal cut matches the native globally closed Komar book in every
actual harmonic point, even if there is no single ambient chart for the cut. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rest_mass_actual_written_corrected_Komar_local
    {g g' F F' : Cov2} {a a' b b' : SpaceTimeModel→ℝ}
    (x : SpaceTimeModel) (σ : ℝ)
    (G : g=ᶠ[𝓝 x]g') (B : F x=F' x) (A : a x=a' x) (Q : b x=b' x) :
    restActualWrittenCorrectedKomarIm g F a b σ x=
      restActualWrittenCorrectedKomarIm g' F' a' b' σ x := by
  have hD (i j k : Ix4) :
      restWrittenMetricFirst g x i j k=restWrittenMetricFirst g' x i j k := by
    have E : (fun y=>g y j k)=ᶠ[𝓝 x](fun y=>g' y j k) :=
      G.mono (fun y Hy=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M j k) Hy)
    change chartPartial (fun y=>g y j k) x i=chartPartial (fun y=>g' y j k) x i
    unfold chartPartial
    rw [E.fderiv_eq]
  have K : restWrittenTimeExterior g x=restWrittenTimeExterior g' x := by
    ext i j
    unfold restWrittenTimeExterior
    rw [hD,hD]
  have H (L L' : Cov2) (E : L x=L' x) :
      hodgeTwo g L x=hodgeTwo g' L' x := by
    ext i j
    simp only [hodgeTwo,raiseTwo,G.eq_of_nhds,E]
  ext i j
  simp only [restActualWrittenCorrectedKomarIm,restWrittenSignedDual,Matrix.of_apply]
  rw [H _ _ K,H _ _ B,A,Q,B]

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y}

structure RestMassActualHarmonicKomarLens
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (P : RestActualNativeSection A H.outside) (o : ActualOrientationOn H.outside)
    (a b : M→ℝ) (p : Y) (y : SpaceModel) (τ c : ℝ) where
  q : M
  f : SpaceTimeModel→SpaceTimeModel
  window : Set SpaceTimeModel
  openW : IsOpen window
  smooth : ContDiffOn ℝ ∞ f window
  maps : MapsTo f window (extChartAt STModel q).target
  near : restTimeWrittenSlice τ y∈window
  time : ∀ x∈window,fderiv ℝ f x (eAxis 0)=c • writtenGenerator H.flow q (f x)
  sign : 0<o.sign q (f (restTimeWrittenSlice τ y))*C.orientation*
    (actualChartJacobian f (restTimeWrittenSlice τ y)).det
  sectionMatch : P.lift ∘ (A.chart p).symm=ᶠ[𝓝 y]
    (fun w=>(extChartAt STModel q).symm (f (restTimeWrittenSlice τ w)))
  metricMatch : C.metric=ᶠ[𝓝 (restTimeWrittenSlice τ y)]actualCoordinatePull f (coordTensor H.g q)
  fieldMatch : C.faraday (restTimeWrittenSlice τ y)=
    actualCoordinatePull f (coordTensor H.F q) (restTimeWrittenSlice τ y)
  electricMatch : C.electric (restTimeWrittenSlice τ y)=
    c*a ((extChartAt STModel q).symm (f (restTimeWrittenSlice τ y)))
  magneticMatch : C.magnetic (restTimeWrittenSlice τ y)=
    c*b ((extChartAt STModel q).symm (f (restTimeWrittenSlice τ y)))

theorem rest_mass_actual_original_Komar_whole_same_harmonic_tail
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (P : RestActualNativeSection A H.outside) (o : ActualOrientationOn H.outside) (a b : M→ℝ)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (rank : ∀ p y,y∈(A.chart p).target→
      let s := P.lift ∘ (A.chart p).symm
      (restMassActualNativeSectionAmbientFrame H s (s y) y).det≠0)
    (p : Y) (τ c R : ℝ) (c0 : 0<c)
    (tar : restActualExteriorOpen R⊆(A.chart p).target)
    (L : ∀ y∈restActualExteriorOpen R,Nonempty (RestMassActualHarmonicKomarLens C P o a b p y τ c)) :
    let B := (P.originalCorrectedKomarBook o a b ha hb rank).scale c
    let K := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
    ∀ y∈restActualExteriorOpen R,B.sign p y=C.orientation ∧
      ∀ i j : Ix3,B.form p y i j=K (restTimeWrittenSlice τ y) i.succ j.succ := by
  intro B K y hy
  obtain ⟨P'⟩ := L y hy
  have J := rest_mass_actual_normalized_Komar_book_reads_exact_same_far_section
    P o a b ha hb rank p y (tar hy) P'.q τ c c0 C.orientation C.sign
    P'.f P'.window P'.openW P'.smooth P'.maps P'.near P'.time P'.sign P'.sectionMatch
  refine ⟨J.1,fun i j=>(J.2 i j).trans ?_⟩
  have E := rest_mass_actual_written_corrected_Komar_local
    (a:=C.electric) (a':=fun z=>c*a ((extChartAt STModel P'.q).symm (P'.f z)))
    (b:=C.magnetic) (b':=fun z=>c*b ((extChartAt STModel P'.q).symm (P'.f z)))
    (restTimeWrittenSlice τ y)
    C.orientation P'.metricMatch P'.fieldMatch P'.electricMatch P'.magneticMatch
  exact congrArg (fun W : Matrix Ix4 Ix4 ℝ=>W i.succ j.succ) E.symm

#print axioms rest_mass_actual_written_corrected_Komar_local
#print axioms rest_mass_actual_original_Komar_whole_same_harmonic_tail
end
end EMClassification.Tod3.RestHarmonic
