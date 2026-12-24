import C30RSeatEndsTheGenuinePhysicalMixedRindlerRoomMayUseItsExactMeasuredAngularFootWithoutChangingItsWriterOrItsOriginalScreenAndThenItsWholeReceivingAngleIsActuallySmooth
import C30RTod5TheOriginalMixedClockPreservesItsOwnCapAngularMetricAtAllTimesInTheExactRegisteredPhysicalRimR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace K]
variable {H:ClassificationInput (M:=M) (S:=S)}{G:Ω×K→M}{κ:ℝ}{k:K}
theorem the_genuine_receiving_foot_of_each_original_mixed_clock_owns_all_angular_transition_derivatives_its_stationary_velocity_and_the_same_physical_screen_of_any_fixed_installed_cap
 [ChartedSpace Ω C][IsManifold PC ∞ C]{t:ℝ}(N:RestActualOriginalPhysicalEndReceipt H t)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))(low l:ℝ)(late:low≤l)
 (target:e.target=Ioi low×ˢ(univ:Set C))
 (smooth:letI:=H.actualOrbitChartedSpace
     ContMDiffOn CutModel (RModel.prod PC) ∞ e e.source ∧ ContMDiffOn (RModel.prod PC) CutModel ∞ e.symm e.target)
 (mark:C≃ₜK)(A:∀k:K,OriginalCountedPhysicalRindlerPatch H G κ k)
 (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
 (account:∀k:K,∀y:C,mark y∈(A k).near→let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
   X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A k).g (θ y)).bilinearComp (mfderiv PC PC θ y) (mfderiv PC PC θ y)):
 let B:=fun k:K=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A k)
 let a:=fun k:K=>mark.toOpenPartialHomeomorph.trans (B k).θ
 let Fp:=fun (z:ℝ×K)=>mark (P.eval z.1 (mark.symm z.2))
 ∀k:K,(a k).source=mark ⁻¹' (A k).near ∧ ContMDiffOn PC PC ∞ (a k) (a k).source ∧ ContMDiffOn PC PC ∞ (a k).symm (a k).target ∧
 ∀m∈(a k).target,let v:=(B k).θ.symm m
 (∀u w:Ω,c30rTod5GenuineMixedLimitingAngularGram (B k).g m u w=
     X.γ ((a k).symm m) (mfderiv PC PC (a k).symm m u) (mfderiv PC PC (a k).symm m w)) ∧
 DifferentiableAt ℝ ((B v).θ∘(B k).θ.symm) m ∧
 DifferentiableAt ℝ ((B k).θ∘(B v).θ.symm) ((B v).θ v) ∧
 DifferentiableAt ℝ (fun t:ℝ=>(B k).θ (Fp (t,v))) 0:=by
 intro B a Fp
 have geom(k:K):=(the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N e low l late target smooth mark (A k) event)
 have src(k:K):(a k).source=mark ⁻¹' (A k).near:=(geom k).1
 have forward(k:K)(y:C)(hy:y∈(a k).source):MDifferentiableAt PC PC (a k) y:=
   ((geom k).2.1.contMDiffAt ((a k).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
 have back(k:K)(v:Ω)(hv:v∈(a k).target):MDifferentiableAt PC PC (a k).symm v:=
   ((geom k).2.2.1.contMDiffAt ((a k).open_target.mem_nhds hv)).mdifferentiableAt (by simp)
 have xy(k h:K):((a h)∘(a k).symm:Ω→Ω)=((B h).θ∘(B k).θ.symm:Ω→Ω):=by
   funext z; change (B h).θ (mark (mark.symm ((B k).θ.symm z)))=_
   rw [mark.apply_symm_apply] <;>rfl
 intro k; refine ⟨src k,(geom k).2.1,(geom k).2.2.1,?_⟩
 intro m hm v
 let x:=(a k).symm m
 have ky:x∈(a k).source:=(a k).map_target hm
 have readm:(a k) x=m:=(a k).right_inv hm
 have vx:mark x=v:=mark.apply_symm_apply _
 have vy:x∈(a v).source:=by rw [src];change mark x∈(A v).near;rw [vx];exact (A v).center
 have ty:(a v) x∈(a v).target:=(a v).map_source vy
 have xv:(a v).symm ((a v) x)=x:=(a v).left_inv vy
 have vv:(a v) x=(B v).θ v:=by change (B v).θ (mark x)=_;rw [vx]
 have L(u:Ω):mfderiv PC PC (a k) x (mfderiv PC PC (a k).symm m u)=u:=by
   have h:((a k)∘(a k).symm:Ω→Ω)=ᶠ[𝓝 m] id:=((a k).open_target.eventually_mem hm).mono (fun z hz=>(a k).right_inv hz)
   have d:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) m (forward k x ky) (back k m hm) u
   rw [h.mfderiv_eq,mfderiv_id] at d
   exact d.symm
 refine ⟨?_,?_,?_,?_⟩
 · intro u w
   have ay:mark x∈(A k).near:=by rwa [src k] at ky
   have eq:=account k x ay
   change X.γ x=(c30rTod5GenuineMixedLimitingAngularGram (B k).g ((a k) x)).bilinearComp (mfderiv PC PC (a k) x) (mfderiv PC PC (a k) x) at eq
   change _=X.γ x _ _;rw [eq]
   change _=c30rTod5GenuineMixedLimitingAngularGram (B k).g ((a k) x) _ _
   rw [readm]
   exact (congrArg₂ (fun (v₁ v₂:Ω)=>c30rTod5GenuineMixedLimitingAngularGram (B k).g m v₁ v₂) (L u) (L w)).symm
 · rw [←xy k v];exact mdifferentiableAt_iff_differentiableAt.mp ((forward v x vy).comp m (back k m hm))
 · rw [←vv,←xy v k]
   have ff:MDifferentiableAt PC PC (a k) ((a v).symm ((a v) x)):=by rw [xv];exact forward k x ky
   exact mdifferentiableAt_iff_differentiableAt.mp (ff.comp _ (back v _ ty))
 · have sm:ContMDiff RModel PC ∞ (fun s:ℝ=>P.eval s x):=flow.comp (contMDiff_id.prodMk contMDiff_const)
   have ff:MDifferentiableAt PC PC (a k) (P.eval 0 x):=by rw [P.zero];exact forward k x ky
   have timed:=mdifferentiableAt_iff_differentiableAt.mp (ff.comp 0 ((sm.mdifferentiable (by simp)) 0))
   change DifferentiableAt ℝ ((a k) ∘ (fun s:ℝ=>P.eval s x)) 0
   exact timed
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_receiving_foot_of_each_original_mixed_clock_owns_all_angular_transition_derivatives_its_stationary_velocity_and_the_same_physical_screen_of_any_fixed_installed_cap
