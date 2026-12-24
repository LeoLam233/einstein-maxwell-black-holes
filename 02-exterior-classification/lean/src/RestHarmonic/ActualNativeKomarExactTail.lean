import integration_tod3.RestActualNativeKomarFarRead

/-! The globally closed original Komar book, scaled once by the
actual positive rest-time factor, reads exactly the far
physical Komar field in the same harmonic time cut. This is
the equality consumed by the original ADM no-inner proof. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y}

theorem rest_mass_actual_normalized_Komar_book_reads_exact_same_far_section
    (P : RestActualNativeSection A H.outside) (o : ActualOrientationOn H.outside) (a b : M→ℝ)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (rank : ∀ p y,y∈(A.chart p).target→
      let s := P.lift ∘ (A.chart p).symm
      (restMassActualNativeSectionAmbientFrame H s (s y) y).det≠0)
    (p : Y) (y : SpaceModel) (hy : y∈(A.chart p).target) (q : M)
    (τ c : ℝ) (c0 : 0<c) (σ : ℝ) (σu : σ=1 ∨ σ= -1)
    (f : SpaceTimeModel→SpaceTimeModel) (V : Set SpaceTimeModel)
    (O : IsOpen V) (F : ContDiffOn ℝ ∞ f V)
    (maps : MapsTo f V (extChartAt STModel q).target)
    (hz : restTimeWrittenSlice τ y∈V)
    (time : ∀ x∈V,fderiv ℝ f x (eAxis 0)=c • writtenGenerator H.flow q (f x))
    (ori : 0<o.sign q (f (restTimeWrittenSlice τ y))*σ*(actualChartJacobian f (restTimeWrittenSlice τ y)).det)
    (actual : let ι := P.lift ∘ (A.chart p).symm
      ι=ᶠ[𝓝 y](fun w=>(extChartAt STModel q).symm (f (restTimeWrittenSlice τ w)))) :
    let B := (P.originalCorrectedKomarBook o a b ha hb rank).scale c
    let g := actualCoordinatePull f (coordTensor H.g q)
    let F := actualCoordinatePull f (coordTensor H.F q)
    let s := fun x=>(extChartAt STModel q).symm (f x)
    let K := restActualWrittenCorrectedKomarIm g F (fun x=>c*a (s x)) (fun x=>c*b (s x)) σ
    B.sign p y=σ ∧ ∀ i j : Ix3,B.form p y i j=K (restTimeWrittenSlice τ y) i.succ j.succ := by
  let ι := P.lift ∘ (A.chart p).symm
  let e := extChartAt STModel q
  let z := restTimeWrittenSlice τ y
  let s := fun x=>e.symm (f x)
  let H₀ := actualCorrectedTwistTwo H o a b
  have d := ((F z hz).contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)
  have iv : ι y=s z := actual.eq_of_nhds
  have isrc : ι y∈e.source := by
    rw [iv]
    exact e.map_target (maps hz)
  have out : s z∈H.outside := iv ▸ P.image (mem_univ _)
  have written : e ∘ ι=ᶠ[𝓝 y](f ∘ restTimeWrittenSlice τ) := by
    have near : ∀ᶠ w in 𝓝 y,restTimeWrittenSlice τ w∈V :=
      (rest_true_time_slice_continuous τ).continuousAt.eventually (O.mem_nhds hz)
    filter_upwards [actual,near] with w hw hwV
    change e (ι w)=f (restTimeWrittenSlice τ w)
    change ι w=e.symm (f (restTimeWrittenSlice τ w)) at hw
    rw [hw,e.right_inv (maps hwV)]
  have localC := (P.written p y hy).contMDiffAt ((A.chart p).open_target.mem_nhds hy)
  have K := rest_mass_actual_normalized_written_Komar_reads_one_ambient_form H o a b q f V
    O F maps c time z hz out σ σu ori
  refine ⟨?_,?_⟩
  · change restMassActualNativeSectionPointSign H o ι y=σ
    exact rest_mass_actual_native_far_section_reads_chosen_orientation H o ι q y localC
      (iv.symm ▸ out) isrc f τ c c0 d written (time z hz) σ σu ori
  · intro i j
    change c*restMassActualNativeSpatialSectionPull ι H₀ y i j=_
    have Hread := rest_mass_actual_native_section_reads_in_any_ambient_chart ι H₀ y q localC isrc i j
    rw [Hread]
    have E : restMassActualSpatialPullTwo (e ∘ ι) (coordTensor H₀ q) y i j=
        restMassActualSpatialPullTwo (f ∘ restTimeWrittenSlice τ) (coordTensor H₀ q) y i j := by
      have D := d.hasFDerivAt.comp y (rest_time_written_slice_hasFDerivAt τ y)
      have J := D.congr_of_eventuallyEq written
      rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ J.differentiableAt,
        rest_mass_actual_spatial_pull_two_reads_true_jacobian _ _ _ D.differentiableAt,
        written.eq_of_nhds,J.fderiv,D.fderiv]
    rw [E,rest_mass_actual_spatial_pull_is_time_slice_spatial_block f (coordTensor H₀ q) τ y d]
    exact (congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i.succ j.succ) K).symm

#print axioms rest_mass_actual_normalized_Komar_book_reads_exact_same_far_section
end
end EMClassification.Tod3.RestHarmonic
