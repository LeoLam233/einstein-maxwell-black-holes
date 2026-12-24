import C30RSeatEndsAllRealLogRatiosOfTheReachedMaterialFibreHaveExactlyTheOriginalSpacetimeReadingOfTheOneBalancedReferenceOnTheWholePartlyMissingComponentEvenPastTheSmallCoordinateSquareR2
import C30RSeatEndsTheEntireBalancedReferenceOfThePartlyMissingOriginalComponentRetainsItsTwoObservedPhysicalMiddleNormalsAndTheSameOldOrdinaryArmGraphs
import C30RSeatEndsTheCanonicalSpacetimeExponentialAtEveryTrueSignedMaterialMiddlePointRespectsTheEntireActualStationaryActionAndTheFixedAngularPeriodActsDiagonallyOnBothFiniteAxesR3
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)

/-- The comparison is on exactly the same labelled angular body and
the same diagonal.  A diverging cut time is allowed: compare a bounded
strip of the original period, then propagate by the measured boost. -/
theorem every_reached_angular_mark_of_the_same_balanced_partial_component_reads_all_its_stationary_log_times_in_the_actual_observer_normal_exponential
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (W:Set ↥c.val)(wo:IsOpen W)(wu:W⊆Subtype.val ⁻¹' U)
 (F:StationaryFlow ↥c.val)(f:Ω×↥c.val→M)(w:↥c.val→ℝ)(wc:Continuous w)
 (κ T a d:ℝ)(gt:1<a)(kp:0<κ)(tim:Real.log a/κ=T)(dp:0<d)(fixed:∀y,F.eval T y=y)
 (period:∀x:↥W,let m:=b ⟨x.val.val,wu x.property⟩;let p:=m.val.point
    H.flow.eval T p=p ∧ H.framePush T p ((B m).gaugedOutgoing (h m))=a • (B m).gaugedOutgoing (h m) ∧
    H.framePush T p ((B m).gaugedIncoming (h m))=a⁻¹ • (B m).gaugedIncoming (h m))
 (middle:∀y∈W,∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=partialMaterialMiddleFlight R c U b B h z):
 let i:=fun m:↥W=>b ⟨m.val.val,wu m.property⟩
 let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
 (∀n∈truePositiveNormalSquare d,∀x:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
     0<r ∧ r<d ∧ G (n,x)=H.flow.eval t (G ((r,r),F.eval (-t) x)))→
 ∀y:↥W,∀ᶠ z:ℝ×↥W in 𝓝 (0,y), 0<z.1→∀t:ℝ,
   H.actualExpBase (phase (i z.2) (z.1*Real.exp (t-w z.2.val)) (z.1*Real.exp (-(t-w z.2.val))))=
     H.flow.eval (t/κ) (G ((z.1,z.1),F.eval (-(t/κ)) z.2.val)):=by
 classical
 intro i X q phase G each
 let price:=fun x:↥c.val=>Real.exp (-w x)
 let N:=fun z:Ω×↥c.val=>(trueNormalFibreMove (price z.2) z.1,z.2)
 have pc:Continuous price:=Real.continuous_exp.comp wc.neg
 have nc:Continuous N:=((pc.comp continuous_snd |>.mul (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).div (pc.comp continuous_snd) (fun x=>Real.exp_ne_zero _))).prodMk continuous_snd
 have n0(x:↥c.val):N (0,x)=(0,x):=by
   change ((price x*(0:ℝ),(0:ℝ)/price x),x)=((0,0),x)
   rw [mul_zero,zero_div]
 let J:=fun z:Ω×↥c.val=>partialMaterialMiddleFlight R c U b B h (N z)
 have read(x:↥W)(u v:ℝ):J ((u,v),x.val)=H.actualExpBase (phase (i x) (price x.val*u) (v/price x.val)):=by
   change partialMaterialMiddleFlight R c U b B h ((price x.val*u,v/price x.val),x.val)=_
   have hx:x.val.val∈U:=wu x.property
   simp only [partialMaterialMiddleFlight,dif_pos hx]
   rfl
 have law(x:↥W)(u v:ℝ):J ((a*u,a⁻¹*v),x.val)=H.flow.eval T (J ((u,v),x.val)):=by
   rw [read,read]
   obtain ⟨pt,vec⟩:=period x
   rw [show price x.val*(a*u)=a*(price x.val*u) by ring,show (a⁻¹*v)/price x.val=a⁻¹*(v/price x.val) by ring]
   exact (the_actual_positive_angular_return_on_one_reached_original_mark_moves_its_entire_signed_normal_exponential_by_the_measured_reciprocal_scale H B h (i x) T a pt vec (price x.val*u) (v/price x.val)).2
 intro y
 have per:∀ᶠ x:↥c.val in 𝓝 y.val,∀u v:ℝ,J ((a*u,a⁻¹*v),x)=H.flow.eval T (J ((u,v),x)):=
   Filter.Eventually.mono (wo.mem_nhds y.property) (fun x hx=>law ⟨x,hx⟩)
 have loc:∀ᶠ z:Ω×↥c.val in 𝓝 (0,y.val),0<z.1.1→0<z.1.2→G z=J z:=by
   have near:Tendsto N (𝓝 (0,y.val)) (𝓝 (0,y.val)):=by simpa only [n0] using (nc.tendsto ((0:Ω),y.val))
   filter_upwards [near.eventually (middle y.val y.property)] with z eq
   intro a0 b0;exact eq (mul_pos (Real.exp_pos _) a0) (div_pos b0 (Real.exp_pos _))
 have full:=the_true_signed_middle_logarithm_is_everywhere_the_stationary_orbit_of_the_same_whole_component_balanced_zero_time_reference_near_each_registered_middle_angle H F G J κ T a d gt kp tim dp fixed each y.val per loc
 let lift:=fun z:ℝ×↥W=>(z.1,z.2.val)
 have tend:Tendsto lift (𝓝 (0,y)) (𝓝 (0,y.val)):=continuous_fst.continuousAt.tendsto.prodMk_nhds ((continuous_subtype_val.comp continuous_snd).tendsto ((0:ℝ),y))
 filter_upwards [tend.eventually full] with z eq
 intro rp t
 have one:=eq rp t
 change J ((z.1*Real.exp t,z.1*Real.exp (-t)),z.2.val)=_ at one
 rw [read] at one
 have k1:price z.2.val*(z.1*Real.exp t)=z.1*Real.exp (t-w z.2.val):=by
   rw [Real.exp_sub,div_eq_mul_inv];change Real.exp (-w _)*_=_
   rw [Real.exp_neg];ring
 have k2:(z.1*Real.exp (-t))/price z.2.val=z.1*Real.exp (-(t-w z.2.val)):=by
   rw [neg_sub,Real.exp_sub];simp only [price,Real.exp_neg,div_eq_mul_inv,inv_inv];ring
 rwa [k1,k2] at one
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_reached_angular_mark_of_the_same_balanced_partial_component_reads_all_its_stationary_log_times_in_the_actual_observer_normal_exponential
