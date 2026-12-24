import C30RSeatEndsTheGenuineInstallationOfTheChosenPhysicalCapPaysBothTheOldCoreAndAllFourAngularReadingsForItsOneActualSolverGraphOnTheWholeTransitionAndRetainedNeck
namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 [Finite I][Fintype (Option I)] {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q" => C30RBase H
local instance c30rActualOrbitFixedLateView2233 : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => (Σ j:Idx,Ang j)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)



private theorem same_physical_inner_cut_width_is_small_for_all_late_actual_integers (h δ:ℝ)(dp:0<δ):
 ∃n₀:ℕ,∀n≥n₀,∀c:ℝ,c=h+(n:ℝ)+1+1+Real.log 8+1→
 c30rTod5OriginalRatioScale false c<δ:=by
 obtain ⟨n₀,ng⟩:=exists_nat_gt (-Real.log (δ/4)-(h+1+1+Real.log 8+1))
 refine ⟨n₀,?_⟩
 intro n hn c he
 have ne:(n₀:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have hc:-Real.log (δ/4)<c:=by linarith only [he,ng,ne]
 have e:Real.exp (-c)<δ/4:=calc
   _ < Real.exp (Real.log (δ/4)) := Real.exp_lt_exp.mpr (by linarith only [hc])
   _ = _ := Real.exp_log (by positivity)
 change 4*Real.exp (-c)<δ
 linarith only [e]

private theorem same_physical_gap_read_uses_its_actual_unit_at_the_given_head
 (p φ:ℝ→ℝ)(v g b c:ℝ)(original:∀s,p s=v*(Real.exp (-s)-Real.exp (-c)))
 (same:∀s,p s=φ s)(unit:φ b=1)(gap:g=(c30rTod5PhysicalDepthGap false c b)⁻¹):
 (∀s,p s=g*(Real.exp (-s)-Real.exp (-c))) ∧ (φ=fun s=>g*(Real.exp (-s)-Real.exp (-c))):=by
 let h:=Real.exp (-b)-Real.exp (-c)
 have pay:v*h=1:=((original b).symm.trans (same b)).trans unit
 have nz:h≠0:=by intro bad;rw [bad,mul_zero] at pay;exact zero_ne_one pay
 have coeff:v=g:=by
   rw [gap]
   change v=h⁻¹
   apply (mul_right_cancel₀ nz)
   rw [pay,inv_mul_cancel₀ nz]
 have read:∀s,p s=g*(Real.exp (-s)-Real.exp (-c)):=fun s=>(original s).trans (congrArg (fun t:ℝ=>t*(Real.exp (-s)-Real.exp (-c))) coeff)
 exact ⟨read,funext (fun s=>(same s).symm.trans (read s))⟩

set_option maxHeartbeats 0 in
theorem the_single_unchanged_and_installed_physical_inner_cap_pays_both_old_solver_curvatures_on_its_actual_glued_neck_at_every_sufficiently_late_original_integer_cut_with_only_the_raw_recorded_radius
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(i:I)(κ:ℝ):
 letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
 letI(k:I):ChartedSpace Ω (Y k):=B.ch (some k)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 ∀(X:∀k:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y k)),
 EveryTrueOldClosedTransitionPointOfTheChosenPhysicalCapPaysTheSameFiveSolverTests N Qe B i κ 1 (1/2) (decide (κ=0)) (X i)→
 EachActualOldRetainedPointInAnOriginalRegisteredEndHasBothSignedSolverPressuresAndCurvatures N Qe B.log (some i) 1 (1/2) (decide (κ=0))→
 ∃rMax>0,∀r₀∈Ioc (0:ℝ) rMax,∀a₀:Idx→ℝ,∃n₀:ℕ,∀n≥n₀,
 ∀(head c:Idx→ℝ),(∀k,head k=a₀ k+(n:ℝ)+1)→(∀k,c k=head k+1+Real.log 8+1)→
 ∀(p:Idx→OpenPartialHomeomorph ℝ ℝ){φ:Idx→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q Aw Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart B.log p B.angle j q.val)
 (R:C30RTod5ActualSameTruncationShellRoster A L Idx)(tag:R.label=Sigma.fst)
 (P:C30RTod5OriginalAngularCapSeed R S₁)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₁)
 (installed:∀q,W.model q=P.producesIntrinsicCaps.writtenModel q)
 (scale:P.scale (some i)=c30rTod5OriginalRatioScale false (c (some i)))
 (kind:P.kind (some i)=if decide (κ=0) then .degenerate else .nondegenerate)
 (grav:P.κ (some i)=κ)(clock:P.timeUnits (some i)=1)
 (v:ℝ)(original:∀s,p (some i) s=v*(Real.exp (-s)-Real.exp (-(c (some i)))))
 (readRadius:∀s,p (some i) s=φ (some i) s)(unit:φ (some i) (head (some i))=1)
 (gap:P.gapUnits (some i)=(c30rTod5PhysicalDepthGap false (c (some i)) (head (some i)))⁻¹)
 (lo:R.lo (some i)=P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (hi:R.hi (some i)=3*P.gapUnits (some i)*c30rTod5OriginalRatioScale false (c (some i))/4)
 (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
 (field:∀k:I,∀s y,G.Γ (some k) s y=(X k).Γ y ∧ G.γ (some k) s y=(X k).γ y ∧ G.Yfield (some k) s y=(X k).Y y ∧ G.Wfield (some k) s y=(X k).W y)
 (cap:∀j z,P.Γ j z=G.capGamma B.angle j z ∧ P.γ j z=G.capScreen B.angle j z ∧ P.Y j z=G.capY B.angle j z ∧ P.W j z=G.capW B.angle j z)
 (side:R.side (some i)=Subtype.val ⁻¹' (B.log (some i)).source)
 (old:Bool×Q)(terminal:Aw)(h:ℝ→ℝ)(ref:ℝ),
 let ε:=c30rTod5OriginalRatioScale false (c (some i))
 let ρ:=Real.exp (-(c (some i)))
 ContDiffOn ℝ ∞ h (Ioo (-2*r₀) (2*r₀))→
 EqOn h (fun s:ℝ=>if κ=0 then ref+((ε/4+s)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ))) else ref+(r₀^(1/2:ℝ)-(ε/4+s)^(1/2:ℝ))) (Ioo (3*ε/16) (2*r₀))→
 ∀(x:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))),
 x.val.2∈R.side (some i)→-Real.log r₀≤((B.log (some i)) x.val.2.val).1→
 R.lo (some i)≤D.radius x.val.2.val→∀j,x∈((A.closedWrittenDoubleCover.repackNative L).chart j).source→
 OriginalActualSolverSignsForTheSameUnroundedOrbitGraphAt W old terminal (B.log (some i)) h ρ x j :=by
 classical
 letI:∀j:Idx,ChartedSpace (Nov j) (Ang j):=B.ch
 letI(k:I):ChartedSpace Ω (Y k):=B.ch (some k)
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 intro X s r
 obtain ⟨rMax,rp,test⟩:=the_single_original_installation_of_this_chosen_physical_cap_gives_the_same_actual_old_solver_graph_all_five_tests_on_every_noncap_point_up_to_its_fixed_rim_without_assuming_an_extra_core_read_or_an_angular_slot_equation N Qe B i κ X s r
 refine ⟨rMax,rp,?_⟩
 intro r₀ hr a₀
 obtain ⟨δ,dp,go⟩:=test r₀ hr
 obtain ⟨n₀,pin⟩:=same_physical_inner_cut_width_is_small_for_all_late_actual_integers (a₀ (some i)) δ dp
 refine ⟨n₀,?_⟩
 intro n hn head c headEq cutEq p φ D L A dom rd R tag P W installed scale kind grav clock v original readRadius unit gap lo hi G field cap side old terminal h ref
 have sm:c30rTod5OriginalRatioScale false (c (some i))<δ:=pin n hn _ ((cutEq (some i)).trans (congrArg (fun x:ℝ=>x+1+Real.log 8+1) (headEq (some i))))
 have couple:=same_physical_gap_read_uses_its_actual_unit_at_the_given_head (p (some i)) (φ (some i)) v (P.gapUnits (some i)) (head (some i)) (c (some i)) original readRadius unit gap
 exact go c p D L A dom rd R tag P W installed scale kind grav clock couple.1 lo hi G field cap side couple.2 old terminal h ref sm
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_single_unchanged_and_installed_physical_inner_cap_pays_both_old_solver_curvatures_on_its_actual_glued_neck_at_every_sufficiently_late_original_integer_cut_with_only_the_raw_recorded_radius
