import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteSeamReadsItsTrueAngularTangentAndAllFourOriginalMixedZeroRows
import C30RSeatSpin.OriginalPhysicalTheSameZeroTimeAngularStationaryColumnPreservesThePositiveThreeDimensionalCylinderUnderTheHorizontalTransformR2
import _native_ldh_flux_15.C30RSeatFluxCompatFaceRank

/-! The actual positive half of the signed graph provides normal
orthogonality. Its trace is zero at the original marked seam because
the original stationary vector belongs to the angular image of the
odd graph. The stationarity covector keeps its exact Ernst multiplier
there without supplying a stationary clock at the omitted corner. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5800

theorem the_actual_odd_finite_collars_positive_normal_orthogonality_forces_its_own_zero_switch_and_its_exact_Ernst_shift_at_the_same_seam
    (O P : Set SpaceModel) (sub : P⊆O) (x : SpaceModel) (xo : x∈O) (cl : x∈closure P)
    (xz : x 0=0) (B : SpaceModel→ChartBilinear) (T n : SpaceModel→SpaceTimeModel)
    (J : SpaceModel→SpaceModel→L[ℝ]SpaceTimeModel) (d : SpaceModel→ℝ)
    (bs : ContDiffOn ℝ ∞ B O) (ts : ContDiffOn ℝ ∞ T O) (ns : ContDiffOn ℝ ∞ n O)
    (js : ContDiffOn ℝ ∞ J O) (ds : ContDiffOn ℝ ∞ d O) (dn : d x≠0)
    (w : SpaceModel→ℝ) (odd : ∀z,w (actualGraphFaceReflect z)= -w z)
    (dw : DifferentiableAt ℝ w x) (Q : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (axes : ∀v : SpaceTimeModel,(Q v 0=0 ∧ Q v 1=0)↔v 0=0 ∧ v 1=0)
    (jx : J x=Q.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x))
    (ell : SpaceModel→L[ℝ]ℝ) (rad : ∀v,ell v=0↔v 0=0) (t0 : T x 0=0) (t1 : T x 1=0) :
    let q := fun y=>1+B y (T y) (T y)
    let G₀ := fun y=>nativeOriginalEndCylinderRankForm (B y) (T y) (d y)
    (∀y∈O,q y≠0) →
    (∀y∈P,∀v,G₀ y (n y) (J y v)=0) →
    G₀ x=actualNativeFiniteFaceRankMetric (B x) (T x) (d x) 1 ∧
    (∃v : SpaceModel,ell v=0 ∧ J x v=T x) ∧
    -(G₀ x (n x) (T x))=0 ∧
    ∀v : SpaceModel,B x (T x) (J x v)/q x=(q x/d x)*G₀ x (T x) (J x v) := by
  intro q G₀ qn orth
  have rank : G₀ x=actualNativeFiniteFaceRankMetric (B x) (T x) (d x) 1 := by
    simp only [G₀,nativeOriginalEndCylinderRankForm,actualNativeFiniteFaceRankMetric,one_mul]
  let S := ell.ker.map (J x).toLinearMap
  have sc : ∀z : SpaceTimeModel,z∈S↔z 0=0∧z 1=0 := by
    intro z
    dsimp only [S]
    rw [jx]
    exact the_same_odd_finite_graph_in_its_true_regular_to_null_axes_gives_the_exact_angular_screen_as_the_image_of_its_own_radial_kernel
      w x xz odd dw Q axes ell rad z
  obtain ⟨v,hv,jv⟩ := (sc (T x)).mpr ⟨t0,t1⟩
  have hv₀ : ell v=0 := hv
  have atom : ContDiffOn ℝ ∞ (fun y=>B y (T y) (T y)) O := (bs.clm_apply ts).clm_apply ts
  have qsm : ContDiffOn ℝ ∞ q O := contDiffOn_const.add atom
  have csm : ContDiffOn ℝ ∞ (fun y=>(2+B y (T y) (T y))/(q y)^2) O :=
    (contDiffOn_const.add atom).div (qsm.pow 2) (fun y hy=>pow_ne_zero 2 (qn y hy))
  have col : ContDiffOn ℝ ∞ (fun y=>J y v) O := js.clm_apply contDiffOn_const
  have fsm : ContDiffOn ℝ ∞ (fun y=>G₀ y (n y) (J y v)) O := by
    have a := (bs.clm_apply ns).clm_apply col
    have b := (bs.clm_apply ts).clm_apply ns
    have c := (bs.clm_apply ts).clm_apply col
    refine (ds.mul (a.sub ((csm.mul b).mul c))).congr (fun y _=>?_)
    exact the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression
      (B y) (T y) (d y) (n y) (J y v)
  have near : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.mp cl
  letI : NeBot (𝓝[P] x) := near
  have fc : ContinuousWithinAt (fun y=>G₀ y (n y) (J y v)) P x :=
    (fsm.continuousOn x xo).mono sub
  have ev : (fun _ : SpaceModel=>(0:ℝ))=ᶠ[𝓝[P] x](fun y=>G₀ y (n y) (J y v)) :=
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝[P] x,y∈P from self_mem_nhdsWithin)
      (fun y hy=>(orth y hy v).symm)
  have lim : Tendsto (fun y=>G₀ y (n y) (J y v)) (𝓝[P] x) (𝓝 0) :=
    tendsto_const_nhds.congr' ev
  have zz : G₀ x (n x) (J x v)=0 := tendsto_nhds_unique fc lim
  refine ⟨rank,⟨v,hv₀,jv⟩,?_,?_⟩
  · calc
      -(G₀ x (n x) (T x))= -(G₀ x (n x) (J x v)) :=
        congrArg (fun u : SpaceTimeModel=> -(G₀ x (n x) u)) jv.symm
      _=0 := (congrArg (fun u : ℝ=> -u) zz).trans neg_zero
  · intro u
    have e : G₀ x (T x) (J x u)=(d x/(q x)^2)*B x (T x) (J x u) := by
      rw [rank]
      simpa only [q,one_mul] using
        actual_native_the_same_clock_free_rank_metric_pairs_the_actual_Killing_column_with_the_original_covector
          (B x) (T x) (J x u) (d x) 1 (by simpa only [q,one_mul] using qn x xo)
    rw [e]
    field_simp [qn x xo,dn] <;> ring

#print axioms the_actual_odd_finite_collars_positive_normal_orthogonality_forces_its_own_zero_switch_and_its_exact_Ernst_shift_at_the_same_seam
end
end EMClassification.Tod3.C30RSeatFlux
