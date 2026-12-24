import C30RTod5TheSameMeasuredPartlyMissingModelHasItsOwnActualClockWithoutReplacingItsGaussianOrTruePhysicalMiddleR5
import C30RTod5OneFiniteCoverOfTheActualMixedAngularComponentPaysTheSameRelativeClockOnItsEntireTrueStationaryTailR3
namespace EMClassification.Tod4
open Set Function Filter Topology Tod3.RestHarmonic C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => C30RTod5BalancedNormalCoord
variable {M S C:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Transfer the actual scalar and future-direction tests from the real
balanced exterior flow to any native positive writing of its germ. No
future-vector convention at a virtual angular origin is required. -/
theorem c30rTod5_the_actual_positive_germ_of_a_named_arm_inherits_both_original_clock_reads_and_the_future_velocity_of_the_same_stationary_flight
 (H:ClassificationInput (M:=M) (S:=S))
 (G:Ω×C→M) (W:ℝ→ℝ→C→M) (P:StationaryFlow C)
 (X:E→M) (readAngle:Ω→C) (y₀:Ω) (t ρ:M→ℝ) (κ d η δ:ℝ)
 (dp:0<d) (ep:0<η) (δp:0<δ)
 (same:∀ᶠ z:E in 𝓝 ((0,(0,y₀)):E),0<z.1→0<z.2.1→
   X z=G ((z.1,z.2.1),readAngle z.2.2))
 (inSquare:∀a b:ℝ,(a,b)∈truePositiveNormalSquare d→∀y,W a b y=G ((a,b),y))
 (read:∀a b:ℝ,0<a→0<b→Real.sqrt (a*b)<η→∀y,
   W a b y∈H.outside∧ρ (W a b y)=Real.sqrt (a*b)∧t (W a b y)=(Real.log a-Real.log b)/(2*κ))
 (flow:∀r>0,∀s y,W (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=
   H.flow.eval s (G ((r,r),P.eval (-s) y)))
 (future:∀r∈Ioo (0:ℝ) δ,∀y,FutureCausal H.g H.timeDirection
   (H.flow.eval 0 (G ((r,r),P.eval (-0) y)))
   (velocity (fun s:ℝ=>H.flow.eval s (G ((r,r),P.eval (-s) y))) 0)) :
    (∀ᶠ z:E in 𝓝 ((0,(0,y₀)):E),0<z.1→0<z.2.1→
      t (X z)=(Real.log z.1-Real.log z.2.1)/(2*κ)∧ρ (X z)=Real.sqrt (z.1*z.2.1)) ∧
    (∀ᶠ z:ℝ×Ω in 𝓝 (0,y₀),0<z.1→
      let J:=fun s:ℝ=>X (z.1*Real.exp (κ*s),(z.1*Real.exp (-(κ*s)),z.2))
      FutureCausal H.g H.timeDirection (X (z.1,(z.1,z.2))) (velocity J 0)) := by
  let x₀:E:=(0,(0,y₀))
  let rad:=min d η
  have rpos:0<rad:=lt_min dp ep
  have c₁:Continuous (fun z:E=>z.1):=continuous_fst
  have c₂:Continuous (fun z:E=>z.2.1):=continuous_fst.comp continuous_snd
  have near₁:∀ᶠ z:E in 𝓝 x₀,z.1<rad:=c₁.continuousAt.eventually (Iio_mem_nhds rpos)
  have near₂:∀ᶠ z:E in 𝓝 x₀,z.2.1<rad:=c₂.continuousAt.eventually (Iio_mem_nhds rpos)
  have eq:∀ᶠ z:E in 𝓝 x₀,0<z.1→0<z.2.1→X z=W z.1 z.2.1 (readAngle z.2.2) := by
    filter_upwards [near₁,near₂,same] with z a b h ap bp
    have zn:(z.1,z.2.1)∈truePositiveNormalSquare d:=
      ⟨⟨ap,(lt_min_iff.mp a).1⟩,⟨bp,(lt_min_iff.mp b).1⟩⟩
    exact (h ap bp).trans (inSquare _ _ zn _).symm
  constructor
  · filter_upwards [near₁,near₂,eq] with z a b h ap bp
    have ab:z.1*z.2.1<η^2:=by
      rw [pow_two]
      exact mul_lt_mul'' (lt_min_iff.mp a).2 (lt_min_iff.mp b).2 ap.le bp.le
    have sr:Real.sqrt (z.1*z.2.1)<η:=(Real.sqrt_lt' ep).2 ab
    rw [h ap bp]
    have data:=read _ _ ap bp sr (readAngle z.2.2)
    exact ⟨data.2.2,data.2.1⟩
  · let diag:ℝ×Ω→E:=fun z=>(z.1,(z.1,z.2))
    have c:Continuous diag:=continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
    have tr:Tendsto diag (𝓝 (0,y₀)) (𝓝 x₀):=c.tendsto (0,y₀)
    have openδ:∀ᶠ z:ℝ×Ω in 𝓝 (0,y₀),z.1<δ:=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds δp)
    filter_upwards [tr.eventually (eventually_eventually_nhds.mpr eq),openδ] with z eqN zd rp
    let y:=readAngle z.2
    let N:ℝ→E:=fun s=>(z.1*Real.exp (κ*s),(z.1*Real.exp (-(κ*s)),z.2))
    let J:ℝ→M:=fun s=>H.flow.eval s (G ((z.1,z.1),P.eval (-s) y))
    have at0:N 0=diag z:=by simp [N,diag]
    have co:Continuous N:=by
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).prodMk
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).prodMk continuous_const)
    have tend:Tendsto N (𝓝 0) (𝓝 (diag z)):=by
      have x:=co.tendsto (0:ℝ)
      rw [at0] at x
      exact x
    have eqJ:X∘N=ᶠ[𝓝 (0:ℝ)]J:=by
      filter_upwards [tend.eventually eqN] with s h
      exact (h (mul_pos rp (Real.exp_pos _)) (mul_pos rp (Real.exp_pos _))).trans (flow z.1 rp s y)
    have atJ:X (diag z)=J 0:=by
      have q:=eqJ.self_of_nhds
      change X (N 0)=J 0 at q
      simpa only [at0] using q
    let v:SpaceTimeModel:=velocity (X∘N) 0
    let u:SpaceTimeModel:=velocity J 0
    have dd:v=u:=congrArg (fun L:ℝ→L[ℝ]SpaceTimeModel=>L 1) (eqJ.mfderiv_eq (I:=RModel) (I':=STModel))
    change FutureCausal H.g H.timeDirection (X (diag z)) v
    rw [atJ,dd]
    exact future z.1 ⟨rp,zd⟩ y
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_germ_of_a_named_arm_inherits_both_original_clock_reads_and_the_future_velocity_of_the_same_stationary_flight
