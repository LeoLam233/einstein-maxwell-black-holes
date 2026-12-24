import C30RTod6TheActualGaussianInEitherHandAndTheTwoOriginalMixedEndsProduceTheEntireParameterSectorAndPhysicalObserverOnTheirOwnCommonReceiverBeforeAnyRootIsChosen
import C30RTod6ARealPositiveEndSectorWithItsOriginalUncutClockPaysTheFixedRadiusLapseOfNativeCompactRootsWithoutAnyIndependentMetricChartOrObserverInputs
import C30RTod6OnTheOriginalOrdinaryAndBothMixedPositiveEndsTheSameCompactCapAlreadyContainsEveryTrappedPhysicalMaterialFlightOfAllLateMaximalRoots
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S][TopologicalSpace C]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}


/-- Use the actual orbit origin of this counted end; the reversed Gaussian time changes both boost and stationary clock, and uses the same two positive reciprocal null units. -/
theorem c30rTod6_the_same_original_ordinary_clock_in_either_time_orientation_itself_gives_all_true_late_compact_roots_their_fixed_sphere_base_lapses_without_a_separate_local_sector
 (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (adm.product (0,q)).val<1)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let K:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>K.actualExpBase (V w,r • N w)
 let P:=fun z:ℝ×↥c.val=>D.P.eval z.1 z.2
 ∀(e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(lo:ℝ),
   (∀v>lo,∀w,(adm.product (0,e.symm (v,w))).val=J ((κ/2)*Real.exp (-v)^2) (-((2*v-Real.log (κ/2))/(2*κ)),w))→
 ∀(B v₀:ℝ),0≤B→v₀∈Icc (0:ℝ) 1→∀i:↥c.val,
 c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse Qe adm e (chartAt Ω i) D.P (actualArmSpacetimeRead J κ i) κ (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ B (if up then 1 else -1) lo ((chartAt Ω i) i) v₀:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro K J P e lo event B v₀ bp vi i
 let σ:ℝ:=if up then 1 else -1
 have ss:σ^2=1:=by cases up <;> norm_num [σ]
 have mp:0<Real.sqrt (κ/2):=Real.sqrt_pos.mpr (half_pos kp)
 obtain ⟨η,ep,move⟩:=model.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
 have flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2):=by
   intro r hr v t
   have hR:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩
   have ident:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
   exact (congrArg (fun t₁=>H.flow.eval t₁ (J r v)) ident.symm).trans (((move r hR v).2.1 (σ*t)).symm)
 obtain ⟨A,W,base,observer⟩:=c30rTod6_each_true_positive_ordinary_end_has_its_own_whole_parameter_sector_and_central_physical_observer_on_the_same_actual_receiver_in_either_original_time_orientation adm Qe qa qb qψ gap R c up T tp D ch u V N κ kp model i
 have here:(chartAt Ω i) i∈(chartAt Ω i).target:=(chartAt Ω i).map_source (mem_chart_source Ω i)
 exact c30rTod6_one_true_signed_finite_sector_its_own_material_clock_and_actual_observer_supply_every_fixed_positive_comparison_radius_for_the_original_compact_equations Qe adm e (chartAt Ω i) D.P (actualArmSpacetimeRead J κ i) W.g A.G W.O κ (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ B σ lo kp mp (inv_pos.mpr mp) bp ss ((chartAt Ω i) i) v₀ vi _ base (observer _ _ _ mp (inv_pos.mpr mp) bp)
   (fun raw yRaw=>c30rTod6_the_same_ordinary_unit_clock_of_the_fixed_roster_supplies_the_entire_punctured_support_reader_for_each_of_its_actual_late_filling_annuli adm e J D.P κ σ lo η kp ep ss flight event i _ here raw yRaw)

/-- On either mixed type use the one original marked material orbit, not a fictitious point where both null axes vanish. The comparison includes both orientations of the normal to the same uncut graph. -/
theorem c30rTod6_each_genuine_marked_mixed_clock_itself_delivers_the_closed_parameter_fixed_positive_sphere_lapse_to_the_actual_native_roots_on_its_unchanged_original_page
 {D:Type*}[TopologicalSpace D](adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (adm.product (0,q)).val<1)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(act:StationaryFlow C)
 (κ T η lo:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)
 (ac:Continuous (fun p:ℝ×C=>act.eval p.1 p.2))(per:∀y,act.eval T y=y)
 (action:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀w,
  J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),mark (act.eval s w))=H.flow.eval s (J (p,mark w)))
 (event:∀s>lo,∀y,(adm.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))
 (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (atI:i∈A.near)(B v₀:ℝ)(bp:0≤B)(vi:v₀∈Icc (0:ℝ) 1):
 c30rTod6TheActualClosedParameterMeridianOfNativeRootsPaysItsOwnUniformFixedRadiusLapse Qe adm e (mark.toOpenPartialHomeomorph.trans A.θ) act A.X κ 1 1 B 1 lo (A.θ i) v₀:=by
 classical
 let F:=fun p:ℝ×D=>mark (act.eval p.1 (mark.symm p.2))
 have fc:Continuous F:=mark.continuous.comp (ac.comp (continuous_fst.prodMk (mark.symm.continuous.comp continuous_snd)))
 have id₀(x:D):F (0,x)=x:=by simp [F,act.zero]
 have pe(x:D):F (T,x)=x:=by simp [F,per]
 have mv:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀v,
  J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,v))=H.flow.eval s (J (p,v)):=by
   intro p hp s hs v
   simpa only [F,mark.apply_symm_apply] using action p hp s hs (mark.symm v)
 have fl:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
     H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (act.eval t w)):=by
   intro r hr t w h
   have rr:((r,r):Ω)∈truePositiveNormalSquare η:=by simp [truePositiveNormalSquare,hr.1,hr.2]
   have yes:(Real.exp (κ*t)*r,Real.exp (-(κ*t))*r)∈truePositiveNormalSquare η:=by simpa only [mul_comm r] using h
   simpa only [mul_comm r] using (action (r,r) rr t yes w).symm
 obtain ⟨base,obs⟩:=c30rTod6_the_same_actual_attained_or_missing_corner_receiver_has_its_own_whole_parameter_signed_sector_and_physical_observer_before_selecting_any_filling_root adm Qe qa qb qψ gap J κ T η kp tp ep F fc id₀ pe mv i A W
 exact c30rTod6_one_true_signed_finite_sector_its_own_material_clock_and_actual_observer_supply_every_fixed_positive_comparison_radius_for_the_original_compact_equations Qe adm e (mark.toOpenPartialHomeomorph.trans A.θ) act A.X W.g A.g W.O κ 1 1 B 1 lo kp zero_lt_one zero_lt_one bp (by norm_num) (A.θ i) v₀ vi _ base (obs 1 1 B zero_lt_one zero_lt_one bp)
   (fun raw yRaw=>c30rTod6_the_same_marked_material_clock_of_either_mixed_finite_end_supplies_the_entire_punctured_support_reader_for_its_actual_compact_fillings adm e mark J κ η lo ep act fl event i A i atI raw yRaw)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_ordinary_clock_in_either_time_orientation_itself_gives_all_true_late_compact_roots_their_fixed_sphere_base_lapses_without_a_separate_local_sector
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_genuine_marked_mixed_clock_itself_delivers_the_closed_parameter_fixed_positive_sphere_lapse_to_the_actual_native_roots_on_its_unchanged_original_page
