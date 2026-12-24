import C30RTod5TheOriginalExtremeUnitRatioRoomPaysItsTruePhysicalDifferentialAndItsStrictUnscaledCorotatingTimeLeg

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace C][ChartedSpace Ω C]

/-- A strictly negative square at the original measured unit ratio
gives the same physical timelike tangent at any unscaled time,
not merely at a preselected finite time or for the undeformed metric. -/
theorem c30rTod5_the_same_unit_ratio_extreme_time_direction_is_timelike_at_its_unscaled_event_for_any_original_tensor
 (g:MetricField M)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(i:C)(r t:ℝ)(θ w:Ω)(rp:0<r):
 let X₁:=originalChargedScaledCorotatingEvent J i Γ Φ r
 let z:=originalChargedNativePhaseVector (r*t,1,θ)
 let a:=mfderiv NativeSpaceTimeModel STModel X₁ z (originalSharpExtremeTimeMinusDriftTangent 1 w)
 let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
 let q:=originalChargedNativePhaseVector (t,r,θ)
 let b:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
 g (X₁ z) a a<0→g (X q) b b<0:=by
 intro X₁ z a X q b neg
 have sm:MDifferentiableAt NativeSpaceTimeModel STModel X₁ z:=by
   by_contra h
   have az:a=0:=by
     change mfderiv NativeSpaceTimeModel STModel X₁ z (originalSharpExtremeTimeMinusDriftTangent 1 w)=0
     rw [mfderiv_zero_of_not_mdifferentiableAt h]
     rfl
   simpa only [az,map_zero,ContinuousLinearMap.zero_apply,lt_irrefl] using neg
 have h:=the_same_extreme_scaled_event_and_its_full_unscaled_terminal_writer_send_their_respective_time_minus_drift_vectors_to_exactly_the_same_original_physical_tangent_after_the_true_scale
    J Γ Φ i r rp (r*t) 1 θ w
 have tr:(r*t)/r=t:=(div_eq_iff rp.ne').mpr (mul_comm r t)
 have event:X₁ z=X q:=by simpa only [X₁,X,z,q,tr,mul_one] using h.1
 have vel:(b:E)=r • (a:E):=by
   have k:=h.2 sm
   change (mfderiv NativeSpaceTimeModel STModel X
      (originalChargedNativePhaseVector (r*t/r,r*1,θ)) (originalSharpExtremeTimeMinusDriftTangent (r*1) w):E)=r • (a:E) at k
   rw [mul_one] at k
   have zz:originalChargedNativePhaseVector (r*t/r,r,θ)=q:=by simp only [tr,q]
   change (mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w):E)=_
   have point:=congrArg (fun x:E=>(mfderiv NativeSpaceTimeModel STModel X x (originalSharpExtremeTimeMinusDriftTangent r w):E)) zz
   exact point.symm.trans k
 have paired:g (X q) (b:E) (b:E)=g (X₁ z) (r • (a:E)) (r • (a:E)):=
   (congrArg (fun p:M=>g p (b:E) (b:E)) event).symm.trans
     (congrArg (fun x:E=>g (X₁ z) x x) vel)
 rw [paired]
 have scale:g (X₁ z) (r • (a:E)) (r • (a:E))=r^2*g (X₁ z) a a:=by
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
   ring
 rw [scale]
 exact mul_neg_of_pos_of_neg (sq_pos_of_pos rp) neg

variable [CompactSpace C][IsManifold PC ∞ C]

/-- These are the physical unscaled lines used to recover the smooth
all-angle contact roof of any actual late section. The receiving
angle and the positive scale are selected before the physical time
and before choosing any admitted maximal graph. -/
theorem c30rTod5_the_actual_compact_extreme_angular_body_has_its_uniform_unscaled_timelike_travel_at_all_parameters_and_all_times
 (g:ℝ→MetricField M)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(W:∀y:C,TangentSpace PC y)
 (d:C→ℝ)(dp:∀i,0<d i)(w:C→Ω→Ω)
 (read:∀i y,y∈(chartAt Ω i).source→(chartAt Ω i) y∈closedBall (chartAt Ω i i) (d i)→
   mfderiv PC PC (chartAt Ω i) y (W y)=w i ((chartAt Ω i) y))
 (localPrice:∀i:C,∃a>0,∀r∈Ioo (0:ℝ) a,∀s∈Icc (0:ℝ) 1,∀t:ℝ,∀θ∈closedBall (chartAt Ω i i) (d i),
   let X:=originalChargedScaledCorotatingEvent J i Γ Φ r
   let z:=originalChargedNativePhaseVector (t,1,θ)
   let v:=mfderiv NativeSpaceTimeModel STModel X z (originalSharpExtremeTimeMinusDriftTangent 1 (w i θ))
   g s (X z) v v<0):
 ∃a>0,∀s∈Icc (0:ℝ) 1,∀r∈Ioo (0:ℝ) a,∀t:ℝ,∀y:C,∃i:C,y∈(chartAt Ω i).source ∧
   let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
   let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
   let w:=mfderiv PC PC (chartAt Ω i) y (W y)
   let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
   g s (X q) v v<0:=by
  classical
  choose a ap pay using localPrice
  let e(i:C):OpenPartialHomeomorph C Ω:=chartAt Ω i
  let U(i:C):Set C:=(e i).source∩(e i) ⁻¹' ball (e i i) (d i)
  have Uo(i:C):IsOpen (U i):=(e i).continuousOn.isOpen_inter_preimage (e i).open_source isOpen_ball
  have Ui(i:C):i∈U i:=⟨mem_chart_source Ω i,mem_ball_self (dp i)⟩
  obtain ⟨F,fc⟩:=isCompact_univ.elim_finite_subcover U Uo (fun i _=>mem_iUnion.mpr ⟨i,Ui i⟩)
  have lower(T:Finset C):∃r>0,∀i∈T,r≤a i:=by
    induction T using Finset.induction_on with
    | empty=>exact ⟨1,one_pos,by simp⟩
    | @insert i T hi ih=>
      obtain ⟨q,qp,near⟩:=ih
      refine ⟨min q (a i),lt_min qp (ap i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (near j hj)
  obtain ⟨ρ,ρp,common⟩:=lower F
  refine ⟨ρ,ρp,?_⟩
  intro s ss r hr t y
  obtain ⟨i,iF,yi⟩:=mem_iUnion₂.mp (fc (mem_univ y))
  have yr:(e i) y∈closedBall (e i i) (d i):=ball_subset_closedBall yi.2
  refine ⟨i,yi.1,?_⟩
  have neg:=c30rTod5_the_same_unit_ratio_extreme_time_direction_is_timelike_at_its_unscaled_event_for_any_original_tensor
      (g s) J Γ Φ i r t ((e i) y) (w i ((e i) y)) hr.1
      (pay i r ⟨hr.1,hr.2.trans_le (common i iF)⟩ s ss (r*t) _ yr)
  simpa only [read i y yi.1 yr] using neg

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_unit_ratio_extreme_time_direction_is_timelike_at_its_unscaled_event_for_any_original_tensor
#print axioms EMClassification.Tod4.c30rTod5_the_actual_compact_extreme_angular_body_has_its_uniform_unscaled_timelike_travel_at_all_parameters_and_all_times
