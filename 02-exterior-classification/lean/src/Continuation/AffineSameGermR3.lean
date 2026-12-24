import C30RLead14RegraphPressureR3
import C30RLead14ActualMaximalReturnR4
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def c30rLead14TrueTiltSpaceProjection (v : SpaceModel) (w : SpaceModel→ℝ) (x : SpaceModel) : SpaceModel :=
  x+w x • v

def c30rLead14TrueTiltOldToNewSpace (v : SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel) : SpaceModel :=
  x-u x • v

/-- The re-graph identity gives a genuine left inverse of the old
spatial projection at the actual root. Differentiating that identity
pays the Jacobian needed to transport maximality. -/
theorem c30rLead14_same_true_implicit_regraph_owns_its_spatial_derivative_unit
    (v : SpaceModel) (u w : SpaceModel→ℝ) (x : SpaceModel)
    (wD : DifferentiableAt ℝ w x)
    (uD : DifferentiableAt ℝ u (c30rLead14TrueTiltSpaceProjection v w x))
    (actual : (fun y=>w y)=ᶠ[𝓝 x] (fun y=>u (c30rLead14TrueTiltSpaceProjection v w y))) :
    (actualSpatialJacobian (c30rLead14TrueTiltSpaceProjection v w) x).det≠0 := by
  let P := c30rLead14TrueTiltSpaceProjection v w
  let R := c30rLead14TrueTiltOldToNewSpace v u
  have dp : DifferentiableAt ℝ P x := differentiableAt_id.add (wD.smul (differentiableAt_const v))
  have dr : DifferentiableAt ℝ R (P x) := differentiableAt_id.sub (uD.smul (differentiableAt_const v))
  have eq : R∘P=ᶠ[𝓝 x] (id : SpaceModel→SpaceModel) := by
    filter_upwards [actual] with y Y
    change y+w y • v-u (P y) • v=y
    rw [←Y,add_sub_cancel_right]
  let A := fderiv ℝ P x
  let B := fderiv ℝ R (P x)
  have ba : B.comp A=ContinuousLinearMap.id ℝ SpaceModel := by
    have eq' : fderiv ℝ (R∘P) x=ContinuousLinearMap.id ℝ SpaceModel := by
      rw [eq.fderiv_eq,fderiv_id]
    rw [(dr.hasFDerivAt.comp x dp.hasFDerivAt).fderiv] at eq'
    exact eq'
  have matrix (i j : Ix3) : (actualSpatialTransferMatrix B*actualSpatialTransferMatrix A) i j=
      actualSpatialTransferMatrix (B.comp A) i j := by
    change ((actualSpatialTransferMatrix B).mulVec (fun k=>actualSpatialTransferMatrix A k j)) i=_
    rw [show (fun k=>actualSpatialTransferMatrix A k j)=(fun k=>A (endUnitAxis j) k) from
      funext (fun k=>actual_spatial_transfer_axis A k j),
      actual_spatial_transfer_vector B (A (endUnitAxis j)),actual_spatial_transfer_axis]
    rfl
  have BM : actualSpatialTransferMatrix B*actualSpatialTransferMatrix A=1 := by
    rw [Matrix.ext matrix,ba]
    ext i j
    rw [actual_spatial_transfer_axis]
    change endUnitAxis j i=(1:Matrix Ix3 Ix3 ℝ) i j
    rw [Matrix.one_apply]
    change (if j=i then (1:ℝ) else 0)=(if i=j then 1 else 0)
    by_cases E : i=j
    · subst j; simp
    · simp [E,Ne.symm E]
  have d := congrArg Matrix.det BM
  rw [Matrix.det_mul,Matrix.det_one] at d
  intro z
  change (actualSpatialTransferMatrix A).det=0 at z
  rw [z,mul_zero] at d
  exact zero_ne_one d

/-- Maximality depends on the two-jet of that same actual immersion and
the value of the same normal. The exact chart relations are only
needed on the real open room. -/
theorem c30rLead14_original_maximal_gauge_is_a_two_jet_of_its_own_germ
    (G : Cov2) (j k n m : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (eq : j=ᶠ[𝓝 x] k) (N : n x=m x) :
    actualGraphImmersionMaximalGauge G j n x=actualGraphImmersionMaximalGauge G k m x := by
  obtain ⟨U,hU,Uo,X⟩  := _root_.mem_nhds_iff.mp (show {y|j y=k y}∈𝓝 x from eq)
  have der : fderiv ℝ j=ᶠ[𝓝 x] fderiv ℝ k := by
    filter_upwards [Uo.eventually_mem X] with y Y
    have h : j=ᶠ[𝓝 y] k := (Uo.eventually_mem Y).mono (fun _ Q=>hU Q)
    exact h.fderiv_eq
  have H : actualGraphImmersionNativeH G j x=actualGraphImmersionNativeH G k x := by
    ext i l
    change immersionMetric G j x (endUnitAxis i) (endUnitAxis l)=_
    unfold immersionMetric
    rw [eq.eq_of_nhds,eq.fderiv_eq]
    rfl
  have P (a b : SpaceModel) : immersionSecond G j x a b=immersionSecond G k x a b := by
    rw [immersionSecond_apply,immersionSecond_apply,der.fderiv_eq,eq.fderiv_eq,eq.eq_of_nhds]
  have K : actualGraphImmersionNativeK G j n x=actualGraphImmersionNativeK G k m x := by
    ext i l
    change -chartB G (j x) (n x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis l))=
      -chartB G (k x) (m x) (immersionSecond G k x (endUnitAxis i) (endUnitAxis l))
    rw [eq.eq_of_nhds,N,P]
  unfold actualGraphImmersionMaximalGauge
  rw [H,K]

theorem c30rLead14_written_implicit_affine_graph_is_the_same_original_immersion_germ
    (v : SpaceModel) (u w : SpaceModel→ℝ) (x : SpaceModel)
    (root : w=ᶠ[𝓝 x] (fun y=>u (c30rLead14TrueTiltSpaceProjection v w y))) :
    (c30rLead14TiltWritten v ∘ actualGraphTiltedRepackImmersion w)=ᶠ[𝓝 x]
      (actualGraphTiltedRepackImmersion u ∘ c30rLead14TrueTiltSpaceProjection v w) := by
  filter_upwards [root] with y Y
  apply actualAxisRepack.injective
  change actualAxisRepack (c30rLead14TiltWritten v (actualAxisRepack.symm (w y,y)))=
    actualAxisRepack (actualAxisRepack.symm (u (c30rLead14TrueTiltSpaceProjection v w y),
      c30rLead14TrueTiltSpaceProjection v w y))
  rw [c30rLead14_written_tilt_pays_its_exact_old_time_and_space_columns,
    actualAxisRepack.apply_symm_apply,actualAxisRepack.apply_symm_apply]
  exact Prod.ext Y rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_true_implicit_regraph_owns_its_spatial_derivative_unit
#print axioms EMClassification.Tod4.c30rLead14_original_maximal_gauge_is_a_two_jet_of_its_own_germ
#print axioms EMClassification.Tod4.c30rLead14_written_implicit_affine_graph_is_the_same_original_immersion_germ
