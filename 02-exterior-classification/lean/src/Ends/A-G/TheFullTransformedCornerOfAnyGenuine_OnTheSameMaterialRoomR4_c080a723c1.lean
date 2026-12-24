import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
import C30RSeatEndsTheCanonicalAngularBoundaryTracesOfTheThreeOriginalADMPotentialsAreSmoothInTheSelectedRimClockChartsOfTheSameWhollyAttainedOrPartlyMissingEnd
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem trueAngularSpeed(κ:ℝ)(P:ℝ×Ω→Ω)(x:E)(hs:ContDiffAt ℝ ∞ P (0,(x 2,x 3))):
 let B:=originalErnstTwoNormalAction κ P
 physicalSharpArmAxis (genuineMaterialActionGenerator B x)=deriv (fun t:ℝ=>P (t,(x 2,x 3))) 0:=by
 intro B
 have h(k:Ix4):ContDiff ℝ ∞ (fun w:ℝ×E=>w.2 k):=(axisRead k).contDiff.comp contDiff_snd
 have ang:=hs.comp (0,x) (contDiff_fst.prodMk ((h 2).prodMk (h 3))).contDiffAt
 have rv:ContDiff ℝ ∞ (fun w:ℝ×E=>κ*w.1):=contDiff_const.mul contDiff_fst
 have sm:ContDiffAt ℝ ∞ B (0,x):=((((((Real.contDiff_exp.comp rv).mul (h 0)).contDiffAt.smul contDiffAt_const).add
    (((Real.contDiff_exp.comp rv.neg).mul (h 1)).contDiffAt.smul contDiffAt_const)).add
    ((contDiffAt_fst.comp _ ang).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ ang).smul contDiffAt_const))
 let path:ℝ→ℝ×E:=fun t=>(t,x)
 have path':HasDerivAt path ((1,0):ℝ×E) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
 have db:HasDerivAt (B∘path) (genuineMaterialActionGenerator B x) 0:=
   (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 path'
 let proj:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 have read:proj∘B∘path=(fun t:ℝ=>P (t,(x 2,x 3))):=by
   funext t;ext <;> simp [proj,B,path,originalErnstTwoNormalAction,originalErnstAngularCoordinateLift,eAxis,axisRead]
 have da:=proj.hasFDerivAt.comp_hasDerivAt 0 db
 change HasDerivAt (proj∘B∘path) (physicalSharpArmAxis (genuineMaterialActionGenerator B x)) 0 at da
 rw [read] at da
 exact da.deriv.symm

/-- The *tensor*, as opposed to arbitrary auxiliary fields inside an old
continuation, has just one possible corner.  Compare from the genuine
positive material events and use the three uniquely read literal ADM
traces.  The corner itself need not be a spacetime event. -/
theorem the_true_signed_canonical_metric_at_the_actual_corner_of_each_mixed_room_uses_the_original_three_ADM_traces_and_the_very_same_measured_angular_generator
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Q.a)(qb:adm.magnetic=Q.b)(qψ:adm.twist=Q.ψ)
 (G:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (G (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H G κ i)(R:OriginalCountedSignedSharpRindlerRoom Q adm A)
 (U:OriginalLiteralSignedRindlerPotentialRoom adm A)(s:ℝ)(st:s∈Icc (0:ℝ) 1):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let Y:=deriv (fun t:ℝ=>A.θ (F (t,i))) 0
 let β:=physicalSharpArmAxis
 let γ:=fun u w:Ω=>chartB A.g x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
 let q:=γ Y Y
 let l:=actualAngularCapJitter s
 let h:=actualAngularCapCanonicalFactor s q (U.E₀ x) (U.B₀ x) (U.Ψ₀ x)
 ∀k j:Ix4,R.g s x k j=h*((eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)/2+
   (γ (β (eAxis k)) (β (eAxis j))-l*(2+l*q)/(1+l*q)^2*γ Y (β (eAxis k))*γ Y (β (eAxis j)))):=by
 classical
 intro x Y β γ q l h k j
 let P:=fun w:ℝ×Ω=>A.θ (F (w.1,A.θ.symm w.2))
 let v:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 obtain ⟨O₁,o₁,x₁,g₁,sm,vs,tr⟩:=the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H G κ η ep F fc id₀ act i A
 have x0:x 0=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have x1:x 1=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have bx:(x 2,x 3)=A.θ i:=by ext <;> simp [x,c30rTod5LiftArmScreen,eAxis]
 have vel:β (v x)=Y:=by
   have hh:=trueAngularSpeed κ P x (sm x x₁)
   have e:(fun t:ℝ=>P (t,(x 2,x 3)))=(fun t:ℝ=>A.θ (F (t,i))):=by
     funext t;dsimp only [P];rw [bx,A.θ.left_inv (A.use A.center)]
   exact hh.trans (congrArg (fun f:ℝ→Ω=>deriv f 0) e)
 obtain ⟨nv,mv⟩:=the_two_normal_components_of_that_same_signed_stationary_generator_vanish_at_its_original_corner κ P x x0 x1 (sm x x₁)
 have geom:(∀u w:E,chartB A.g x u w=(u 0*w 1+u 1*w 0)/2+γ (β u) (β w)):=A.true_block.1
 have ns:-(chartB A.g x (v x) (v x))≤0:=by
   have f:=geom (v x) (v x)
   change v x 0=0 at nv
   change v x 1=0 at mv
   simp only [nv,mv,zero_mul,add_zero,zero_div,zero_add] at f
   rw [f,neg_nonpos]
   by_cases eq:β (v x)=0
   · rw [eq];simp [γ,c30rTod5LiftArmScreen,chartB]
   · exact (A.true_block.2 (β (v x)) eq).le
 let O:=O₁∩(U.O:Set E)
 have xu:x∈U.O:=U.contains (U.live i U.center)
 obtain ⟨O₂,o₂,x₂,g₂,good⟩:=the_whole_parameter_deformation_of_every_smooth_physical_signed_field_book_is_jointly_regular_on_one_fixed_neighborhood_of_a_nonpositive_stationary_origin A.g v U.E₀ U.B₀ U.Ψ₀ O (o₁.inter U.O.isOpen) x ⟨x₁,xu⟩
   (fun a b=>(A.smooth a b).1.mono (fun z hz=>g₁ hz.1)) (vs.mono inter_subset_left) (U.smooth.1.mono inter_subset_right)
   (U.smooth.2.1.mono inter_subset_right) (U.smooth.2.2.mono inter_subset_right) ns
 let Mv:ℝ×E→ℝ:=fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight k j (writtenOriginalSignedSharpBook A.g v U.E₀ U.B₀ U.Ψ₀ w))
 let p:ℝ→E:=fun r=>x+r • (eAxis 0+eAxis 1)
 have pc:Continuous p:=continuous_const.add (continuous_id.smul continuous_const)
 have pz:p 0=x:=by simp [p]
 have pr:x∈R.O:=by simpa using R.inside _ (R.cast_foot i R.center) 0 ⟨le_rfl,R.pos.le⟩
 have lim₁:Tendsto (fun r=>R.g s (p r) k j) (𝓝[>] (0:ℝ)) (𝓝 (R.g s x k j)):=by
   have e:ContinuousAt (fun w:ℝ×E=>R.g w.1 w.2 k j) (s,p 0):=by rw [pz];exact (R.signed s st x pr k j).continuousAt
   have hp:ContinuousAt (fun r:ℝ=>(s,p r)) 0:=(continuous_const.prodMk pc).continuousAt
   have ev:ContinuousAt (fun r:ℝ=>R.g s (p r) k j) 0:=by exact ContinuousAt.comp (g:=(fun w:ℝ×E=>R.g w.1 w.2 k j)) (f:=fun r:ℝ=>(s,p r)) e hp
   simpa only [pz] using (ev.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
 have lim₂:Tendsto (fun r=>Mv (s,p r)) (𝓝[>] (0:ℝ)) (𝓝 (Mv (s,x))):=by
   have e:ContinuousAt Mv (s,p 0):=by rw [pz];exact (good s st x x₂ k j).2.2.continuousAt
   have hp:ContinuousAt (fun r:ℝ=>(s,p r)) 0:=(continuous_const.prodMk pc).continuousAt
   have ev:ContinuousAt (fun r:ℝ=>Mv (s,p r)) 0:=by exact ContinuousAt.comp (g:=Mv) (f:=fun r:ℝ=>(s,p r)) e hp
   simpa only [pz] using (ev.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
 have same:∀ᶠ r in 𝓝[>] (0:ℝ),R.g s (p r) k j=Mv (s,p r):=by
   have pr':p 0∈R.O:=pz.symm ▸ pr
   have po:p 0∈O₂:=pz.symm ▸ x₂
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (pc.continuousAt (R.O.isOpen.mem_nhds pr')),mem_nhdsWithin_of_mem_nhds (pc.continuousAt (o₂.mem_nhds po))] with r rr hR hO
   have coords:(p r 0=r)∧(p r 1=r):=by simp [p,x,c30rTod5LiftArmScreen,eAxis]
   have pa:0<p r 0:=coords.1.symm ▸ (show 0<r from rr)
   have pb:0<p r 1:=coords.2.symm ▸ (show 0<r from rr)
   have uo: p r∈U.O:=(g₂ hO).2
   have old:=A.positive_room (p r) (U.under uo) pa pb
   obtain ⟨eq,ee,bb,tw⟩:=U.real _ uo pa pb
   rw [←eq] at ee bb tw
   have read:=the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Q A.X (p r) (v (p r)) (tr _ (g₂ hO).1 pa pb) s k j
   rw [R.physical s st _ hR pa pb]
   change _=actualSharpEightValue (originalSharpSpacetimeBookEight k j (originalSharpSpacetimeReadingBook s (A.g (p r)) (v (p r)) (U.E₀ (p r)) (U.B₀ (p r)) (U.Ψ₀ (p r))))
   rw [old.2.2.2.1,ee,bb,tw,qa,qb,qψ]
   exact read.2
 have idv:=tendsto_nhds_unique lim₁ (lim₂.congr' (same.mono (fun _ h=>h.symm)))
 have formula:=(the_same_actual_nonpositive_corner_generator_in_its_native_normal_frame_gives_exactly_one_deformed_angular_screen_and_one_common_scale_on_the_normal_two_plane A.g x (v x) nv mv geom s (U.E₀ x) (U.B₀ x) (U.Ψ₀ x)).2 k j
 rw [idv]
 change actualSharpEightValue _=_
 change _ = _ at formula
 simpa only [←vel,actualAngularCapJitter,actualAngularCapCanonicalFactor,actualAngularCapCanonicalD,l,h,q,γ,β,writtenOriginalSignedSharpBook,Prod.fst,Prod.snd,c30rTod5LiftArmScreen,actualSharpPhysicalPlaneLift,sub_neg_eq_add,mul_neg,neg_neg,neg_div] using formula

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_signed_canonical_metric_at_the_actual_corner_of_each_mixed_room_uses_the_original_three_ADM_traces_and_the_very_same_measured_angular_generator
