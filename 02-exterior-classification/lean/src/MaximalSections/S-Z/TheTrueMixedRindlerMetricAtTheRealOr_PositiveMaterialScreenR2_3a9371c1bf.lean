import C30RTod5TwoActualMixedEndWritersIdentifyTheSamePhysicalAngularGramByTheirTruePositiveReadingAndItsUniqueZeroLimitR3
import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix
open C30RSeatEnds Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

def c30rTod5GenuineMixedAngularInjection : Ω→L[ℝ]E :=
 (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (eAxis 2)+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (eAxis 3)

def c30rTod5GenuineMixedLimitingAngularGram (g:Cov2)(y:Ω):Ω→L[ℝ]Ω→L[ℝ]ℝ:=
 let L:=c30rTod5GenuineMixedAngularInjection
 (chartB g (L y)).bilinearComp L L

private theorem Lread (w:Ω):c30rTod5GenuineMixedAngularInjection w=c30rTod5LiftArmScreen w:=rfl

private theorem c30rTod5_written_metric_on_two_fixed_legs_is_a_smooth_scalar_in_its_real_room
    (g:Cov2)(O:Set E)(sm:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)(u v:E):
    ContDiffOn ℝ ∞ (fun z=>chartB g z u v) O:=by
  have eq : (fun z=>chartB g z u v)=(fun z:E=>∑i:Ix4,v i*(∑j:Ix4,u j*g z j i)):=by
    funext p
    conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,mul_assoc]
  rw [eq]
  exact ContDiffOn.sum (fun i _=>contDiffOn_const.mul (ContDiffOn.sum (fun j _=>contDiffOn_const.mul (sm j i))))

private theorem sameOriginalSymm (H:ClassificationInput (M:=M) (S:=S))(p:M)(a b:TVec p):H.g p a b=H.g p b a:=by
  obtain ⟨L,m⟩:=H.lorentz p
  rw [m a b,m b a]
  simp only [mul_comm]

private theorem c30rTod5_written_symmetric_metric_pairs_every_two_legs_symmetrically
    (g:Cov2)(p a b:E)(sym:∀i j,g p i j=g p j i):chartB g p a b=chartB g p b a:=by
  rw [←sum_smul_eAxis a,←sum_smul_eAxis b]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [sym j i]
  ring

/-- A truly missing bifurcation point is not given a Lorentz tangent
space. Its written screen is genuinely symmetric by a one-sided
limit of original physical metric evaluations. Strict positivity at
each actual label is then the physical (or completed) normal block's
own bound, not a consequence of the determinant alone. -/
theorem c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label
    (H:ClassificationInput (M:=M) (S:=S)){K:Type*}[TopologicalSpace K]
    (G:Ω×K→M)(κ:ℝ){i:K}(A:OriginalCountedPhysicalRindlerPatch H G κ i):
    let L:=c30rTod5GenuineMixedAngularInjection
    let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g
    let U:=L ⁻¹' (A.O:Set E)
    ContDiffOn ℝ ∞ γ U ∧
    (∀y∈A.near,∀u v,γ (A.θ y) u v=γ (A.θ y) v u) ∧
    (∀u,u≠0→0<γ (A.θ i) u u) :=by
  intro L γ U
  have rate(u v:Ω):ContDiffOn ℝ ∞ (fun z=>γ z u v) U:=
    (c30rTod5_written_metric_on_two_fixed_legs_is_a_smooth_scalar_in_its_real_room
      A.g A.O (fun a b=>(A.smooth a b).1) (L u) (L v)).comp L.contDiff.contDiffOn (fun _ Z=>Z)
  refine ⟨c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form
    γ U (rate _ _) (rate _ _) (rate _ _) (rate _ _),?_,?_⟩
  · intro y Y u v
    let p:ℝ→E:=fun r=>L (A.θ y)+r • (eAxis 0+eAxis 1)
    have ps:ContDiff ℝ ∞ p:=contDiff_const.add (contDiff_id.smul contDiff_const)
    have inside(r:ℝ)(hr:r∈Icc (0:ℝ) A.ζ):p r∈A.O:=by
      exact A.inside (L (A.θ y)) (by rw [Lread];exact A.foot y Y) r hr
    let f(r:ℝ):ℝ:=chartB A.g (p r) (L u) (L v)
    let h(r:ℝ):ℝ:=chartB A.g (p r) (L v) (L u)
    have fS:ContinuousAt f 0:=
      ((c30rTod5_written_metric_on_two_fixed_legs_is_a_smooth_scalar_in_its_real_room
        A.g A.O (fun a b=>(A.smooth a b).1) (L u) (L v)).contDiffAt
        (A.O.isOpen.mem_nhds (inside 0 ⟨le_rfl,A.positive.le⟩))).continuousAt.comp ps.continuous.continuousAt
    have hS:ContinuousAt h 0:=
      ((c30rTod5_written_metric_on_two_fixed_legs_is_a_smooth_scalar_in_its_real_room
        A.g A.O (fun a b=>(A.smooth a b).1) (L v) (L u)).contDiffAt
        (A.O.isOpen.mem_nhds (inside 0 ⟨le_rfl,A.positive.le⟩))).continuousAt.comp ps.continuous.continuousAt
    have near:Ioo (0:ℝ) A.ζ∈nhdsWithin (0:ℝ) (Ioi 0):=inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds A.positive)
    have hEq:Filter.EventuallyEq (nhdsWithin (0:ℝ) (Ioi 0)) f h:=by
      filter_upwards [near] with r R
      have p₀:(p r) 0=r:=by simp [p,L,c30rTod5GenuineMixedAngularInjection,eAxis]
      have p₁:(p r) 1=r:=by simp [p,L,c30rTod5GenuineMixedAngularInjection,eAxis]
      obtain ⟨_,_,_,hr,_⟩:=A.positive_room (p r) (inside r ⟨R.1.le,R.2.le⟩) (p₀.symm ▸ R.1) (p₁.symm ▸ R.1)
      have sym(i j:Ix4):A.g (p r) i j=A.g (p r) j i:=by
        rw [hr]
        change H.g (A.X (p r)) (mfderiv STModel STModel A.X (p r) (eAxis i))
          (mfderiv STModel STModel A.X (p r) (eAxis j)) =
          H.g (A.X (p r)) (mfderiv STModel STModel A.X (p r) (eAxis j))
          (mfderiv STModel STModel A.X (p r) (eAxis i))
        exact sameOriginalSymm H _ _ _
      exact c30rTod5_written_symmetric_metric_pairs_every_two_legs_symmetrically A.g (p r) (L u) (L v) sym
    have lim:Tendsto h (nhdsWithin (0:ℝ) (Ioi 0)) (𝓝 (h 0)):=hS.tendsto.mono_left nhdsWithin_le_nhds
    have eq:f 0=h 0:=tendsto_nhds_unique (fS.tendsto.mono_left nhdsWithin_le_nhds) (lim.congr' hEq.symm)
    change chartB A.g (L (A.θ y)) (L u) (L v)=chartB A.g (L (A.θ y)) (L v) (L u)
    simpa only [f,h,p,zero_smul,add_zero] using eq
  · intro u U₀
    change 0<chartB A.g (L (A.θ i)) (L u) (L u)
    simpa only [L,Lread] using A.true_block.2 u U₀
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label
