import C30RSeatEndsTheVerySameNamedSignedArmOfTheMarkedOriginalComponentOwnsItsActualSmoothStationaryScaleAndAllItsPhysicalFlightsWithoutAnyFurtherCovarianceHypothesisR3
open Filter Set Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
private theorem finite_time_from_periodic_positive_quadrant (κ T:ℝ)(kp:0<κ)(tp:0<T)(D:ℝ→ℝ→Prop)
    (old:∀ᶠ z:Ω in 𝓝 (0:Ω),0<z.1→0<z.2→D (κ*z.1*z.2/2) (Real.log z.1/κ))
    (shift:∀r t,D r t→D r (t+T))(t:ℝ):∀ᶠ r in 𝓝[>] (0:ℝ),D r t:=by
  classical
  obtain ⟨U,un,V,vn,box⟩:=mem_nhds_prod_iff.mp (show {z:Ω|0<z.1→0<z.2→D (κ*z.1*z.2/2) (Real.log z.1/κ)}∈𝓝 ((0:ℝ),0) from old)
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp un
  obtain ⟨n,hn⟩:=exists_nat_gt ((t-Real.log δ/κ)/T)
  have zt:t-Real.log δ/κ<(n:ℝ)*T:=(div_lt_iff₀ tp).mp hn
  have zκ:(t-(n:ℝ)*T)*κ<Real.log δ:=(lt_div_iff₀ kp).mp (by linarith : t-(n:ℝ)*T<Real.log δ/κ)
  let α:=Real.exp (κ*(t-(n:ℝ)*T))
  have pos:0<α:=Real.exp_pos _
  have less:α<δ:=by dsimp only [α];rw [←Real.exp_log dp];exact Real.exp_lt_exp.mpr (by linarith only [zκ,mul_comm κ (t-(n:ℝ)*T)])
  have au:α∈U:=small (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos pos];exact less)
  let β:=fun r:ℝ=>2*r/(κ*α)
  have bc:Continuous β:=(continuous_const.mul continuous_id).div_const _
  have b0:β 0=0:=by simp [β]
  have near:Tendsto β (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have hβ : Tendsto β (𝓝[>] (0:ℝ)) (𝓝 (β 0)) := bc.continuousAt.continuousWithinAt
    rw [b0] at hβ
    exact hβ
  have advance(m:ℕ)(r v:ℝ)(start:D r v):D r (v+(m:ℝ)*T):=by
    induction m with
    | zero=>simpa using start
    | succ m ih=>
        have z:=shift r (v+(m:ℝ)*T) ih
        have times:v+(↑(m+1):ℝ)*T=(v+(m:ℝ)*T)+T:=by push_cast;ring
        rwa [times]
  filter_upwards [near.eventually vn,self_mem_nhdsWithin] with r vb rp
  have bpos:0<β r:=div_pos (mul_pos (by norm_num) rp) (mul_pos kp pos)
  have h:D (κ*α*(β r)/2) (Real.log α/κ):=box (show (α,β r)∈U×ˢV from ⟨au,vb⟩) pos bpos
  have rad:κ*α*(β r)/2=r:=by dsimp only [β];field_simp [kp.ne',pos.ne']
  have tm:Real.log α/κ=t-(n:ℝ)*T:=by dsimp only [α];rw [Real.log_exp];field_simp
  rw [rad,tm] at h
  simpa only [sub_add_cancel] using advance n r _ h

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
theorem the_native_positive_quadrant_of_a_periodic_material_arm_reaches_the_old_physical_DOC_on_a_true_radial_half_ray_at_every_finite_gaussian_time
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(y:C)
    (W:ActualNativeGaussianFermiWriter H J κ T y)(kp:0<κ)(tp:0<T)
    (period:∀r t,J r (t,y)∈H.outside→J r (t+T,y)∈H.outside)(t:ℝ):
    ∀ᶠ r in 𝓝[>] (0:ℝ),J r (t,y)∈H.outside:=by
  let q:=fun n:Ω=>nativeArmNormalCoord y (n,y)
  have ey:=mem_chart_source Ω y
  have qp:q 0∈W.O:=by simpa only [q,nativeArmNormalCoord,nativeArmOriginalCenter,Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add] using W.center
  have first:ContinuousAt (fun n:Ω=>(n,y)) 0:=continuousAt_id.prodMk continuousAt_const
  have qc:ContinuousAt q 0:=(nativeArmNormalCoord_continuousAt y (0,y) ey).comp (f:=fun n:Ω=>(n,y)) first
  have old:∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→J (κ*n.1*n.2/2) (Real.log n.1/κ,y)∈H.outside:=by
    filter_upwards [qc.tendsto.eventually (W.O.isOpen.mem_nhds qp)] with n inn
    intro x z
    obtain ⟨α,β,γ⟩:=nativeArmNormalCoord_values y (n,y)
    have ex:actualArmSpacetimeRead J κ y (q n)∈H.outside:=(W.raw _ inn (α.symm ▸ x) (β.symm ▸ z)).2.1
    dsimp only [actualArmSpacetimeRead,q] at ex
    rwa [α,β,γ,(chartAt Ω y).left_inv ey] at ex
  exact finite_time_from_periodic_positive_quadrant κ T kp tp (fun r t=>J r (t,y)∈H.outside) old period t
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_positive_quadrant_of_a_periodic_material_arm_reaches_the_old_physical_DOC_on_a_true_radial_half_ray_at_every_finite_gaussian_time
