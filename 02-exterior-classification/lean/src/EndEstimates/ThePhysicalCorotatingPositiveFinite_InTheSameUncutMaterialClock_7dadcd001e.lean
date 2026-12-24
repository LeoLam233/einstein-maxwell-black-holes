import C30RTod6TheSameRealPhysicalTimelikeFiberIsReadTimelikeInEveryRegisteredInteriorChartOfItsOwnSharpCompactDoubleAtEveryParameterWithoutAnotherCausalAssumption
import C30RTod6TheActualBoundedSolutionOnEachUncutCompactPositiveDoubleCoversEverySpatialFiberOfBothOriginalRindlerWritersAtItsOwnPhysicalGraphEvent
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The actual positive retained part of one solved sharp double meets each
corotating original finite time fibre exactly once. Its height is measured in
the same bounded time coordinate as its physical event; no second observer,
globally timelike Killing field, single angle chart, or extension of the
physical cut into the cap is an input. -/
theorem c30rTod6_the_literal_positive_copy_of_every_actual_sharp_native_solution_has_one_unique_bounded_time_graph_on_the_entire_material_angular_window_of_the_same_original_positive_end
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (K:Set Q)(d:K→ℝ)[T2Space (ActualFillingDouble d)][ChartedSpace V (ActualFillingDouble d)][IsManifold CutModel ∞ (ActualFillingDouble d)]
 (A:ActualSpatialMetricAtlas (ActualFillingDouble d))(D:ActualFillingNativeADMAtlas A)
 (P:OpenPartialHomeomorph Q (ActualFillingDouble d))(keep:P.source⊆K)
 (copy:∀q (h:q∈P.source),P q=actualFillingDoubleIncl d true ⟨q,keep h⟩)
 (s ν B σ:ℝ)(hs:s∈Icc (0:ℝ) 1)(ss:σ^2=1)(u:ActualFillingDouble d→ᵇℝ)(ub:‖u‖≤B)
 (Creg:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
 (adm:D.pressureAdmissible ν u)(zero:actualFillingCompactADMPhysicalResidual A D ν u=0)
 (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v b,chartB (D.metricAt ν p) (actualAxisRepack.symm (0,y)) v b=graphMinkowskiPair (L v) (L b))
 (U:Set V)(e:OpenPartialHomeomorph Q (ℝ×C))(phase:StationaryFlow C)(depth:V→ℝ)(angle:V→C):
 letI:=H.actualOrbitChartedSpace
 let q:=fun (x:V)(r:ℝ)=>e.symm (depth x,phase.eval (-r) (angle x))
 let Y:=fun (x:V)(r:ℝ)=>(N.product (σ*r,q x r)).val
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
   let a:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t':ℝ,
     D.metricAt ν (P p) (actualAxisRepack.symm (t',a y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t',a y)))→
 (∀x∈U,Continuous (fun r:ℝ=>phase.eval (-r) (angle x)))→
 (∀x∈U,∀y:C,(depth x,y)∈e.target ∧ e.symm (depth x,y)∈P.source)→
 (∀x∈U,∀r∈Ioo (-(B+1)) (B+1),MDifferentiableAt RModel CutModel (q x) r ∧
    c30rOriginalF H (Y x r)<1 ∧ H.g (Y x r) (velocity (Y x) r) (velocity (Y x) r)<0)→
 ∃h:V→ℝ,∀x∈U,|h x|≤B ∧ (∀t:ℝ,σ*t=u (P (q x t)) ↔ t=h x) ∧
  ∃hit:q x (h x)∈K,let p:=actualFillingDoubleIncl d true ⟨q x (h x),hit⟩
  σ*h x=u p ∧ Y x (h x)=(N.product (u p,q x (h x))).val:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro q Y reg flow collar motion
 have qs(x:V)(hx:x∈U)(t:ℝ):q x t∈P.source:=(collar x hx _).2
 have cont(x:V)(hx:x∈U):Continuous (q x):=
   e.continuousOn_symm.comp_continuous (continuous_const.prodMk (flow x hx)) (fun t=>(collar x hx _).1)
 have sol(x:V)(hx:x∈U):∃t∈Icc (-B) B,σ*t=u (P (q x t)):=by
   obtain ⟨t,ht,k,hp,_⟩:=c30rTod6_the_true_bounded_compact_filling_solution_meets_each_saturated_material_time_fiber_at_its_own_literal_uncut_positive_copy_and_its_true_original_product_event N K d P keep copy u B σ ub ss e phase (depth x) (angle x) (Y x) (flow x hx) (collar x hx) (fun _ _=>rfl)
   exact ⟨t,ht,hp.trans (congrArg u (copy _ (qs x hx t))).symm⟩
 let h:=fun x:V=>if hx:x∈U then (sol x hx).choose else 0
 have val(x:V)(hx:x∈U):h x∈Icc (-B) B ∧ σ*h x=u (P (q x (h x))):=by
   dsimp only [h];rw [dif_pos hx];exact (sol x hx).choose_spec
 have absσ:|σ|=1:=by
   have mul:(σ-1)*(σ+1)=0:=by nlinarith
   rcases mul_eq_zero.mp mul with h1|h1
   · rw [show σ=1 by linarith,abs_one]
   · rw [show σ= -1 by linarith,abs_neg,abs_one]
 have bounded(x:V)(t:ℝ)(root:σ*t=u (P (q x t))):|t|≤B:=by
   calc
     |t|=|σ*t|:=by rw [abs_mul,absσ,one_mul]
     _=|u (P (q x t))|:=congrArg abs root
     _≤B:=(show |u (P (q x t))|≤‖u‖ by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (P (q x t))).trans ub
 have apart(x:V)(hx:x∈U)(a b:ℝ)(ab:a<b)(atA:σ*a=u (P (q x a)))(atB:σ*b=u (P (q x b))):False:=by
   have ac:=abs_le.mp (bounded x a atA)
   have bc:=abs_le.mp (bounded x b atB)
   have pq:Continuous (P∘q x):=P.continuousOn.comp_continuous (cont x hx) (fun r=>qs x hx r)
   apply c30rTod6_an_original_native_timelike_fiber_that_rotates_across_any_number_of_actual_charts_has_at_most_one_bounded_solution_height_on_the_same_compact_physical_sheet A D ν u Creg adm zero lor (P∘q x) (fun r:ℝ=>σ*r) a b ab pq.continuousOn (continuous_const.mul continuous_id).continuousOn _ atA atB
   intro t rt
   have hₜ:t∈Ioo (-(B+1)) (B+1):=⟨by linarith [ac.1,rt.1],by linarith [bc.2,rt.2]⟩
   obtain ⟨qd,gap,causal⟩:=motion x hx t hₜ
   exact c30rTod6_each_actual_original_timelike_fiber_of_the_retained_canonical_product_has_an_automatically_timelike_native_velocity_in_the_same_positive_chart_of_every_registered_sharp_ADM_double N Qe A D P s ν t hs (q x) (fun r:ℝ=>σ*r) reg (qs x hx t) qd ((hasDerivAt_id t).const_mul σ).differentiableAt gap causal
 refine ⟨h,?_⟩;intro x hx
 obtain ⟨_,vh⟩:=val x hx
 refine ⟨bounded x (h x) vh,?_,keep (qs x hx (h x)),?_⟩
 · intro t
   constructor
   · intro ht
     rcases lt_trichotomy t (h x) with a|eq|b
     · exact False.elim (apart x hx t (h x) a ht vh)
     · exact eq
     · exact False.elim (apart x hx (h x) t b vh ht)
   · rintro rfl;exact vh
 · intro p
   have rh:σ*h x=u p:=vh.trans (congrArg u (copy _ (qs x hx (h x))))
   exact ⟨rh,congrArg (fun a:ℝ=>(N.product (a,q x (h x))).val) rh⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_literal_positive_copy_of_every_actual_sharp_native_solution_has_one_unique_bounded_time_graph_on_the_entire_material_angular_window_of_the_same_original_positive_end
