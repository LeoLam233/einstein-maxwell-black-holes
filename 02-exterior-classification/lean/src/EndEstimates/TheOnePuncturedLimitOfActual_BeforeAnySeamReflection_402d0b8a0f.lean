import C30RTod6TheActualBaseMetricLapseOfArbitrarilyTiltedRecedingFiniteGraphsConvergesToTheTrueLapseOfTheirSameRegularPhysicalLimit
import C30RTod5TheSameActualSpacelikeFiniteMeridianProducesItsOwnRegularPositiveHalfGraphBeforeOddReflectionR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "R4" => (ℝ×ℝ×Ω)

private def tod6_true_meridian_event (C:E≃L[ℝ]R4)(p:P)(t:ℝ):E:=
 C.symm (p.1*Real.sinh t,p.1*Real.cosh t,p.2)
private def tod6_true_meridian_leg (C:E≃L[ℝ]R4)(r t d:ℝ):E:=
 C.symm (Real.sinh t+r*Real.cosh t*d,Real.cosh t+r*Real.sinh t*d,(0:Ω))
private theorem tod6_true_meridian_two_radial_derivatives (f:ℝ→ℝ)(r:ℝ)(df:DifferentiableAt ℝ f r):
 deriv (fun a=>a*Real.sinh (f a)) r=Real.sinh (f r)+r*Real.cosh (f r)*deriv f r ∧
 deriv (fun a=>a*Real.cosh (f a)) r=Real.cosh (f r)+r*Real.sinh (f r)*deriv f r:=by
 constructor
 · have e:=((hasDerivAt_id r).mul ((Real.hasDerivAt_sinh (f r)).comp r df.hasDerivAt)).deriv
   simpa only [Pi.mul_def,Function.comp_def,_root_.id_def,one_mul,mul_assoc] using e
 · have e:=((hasDerivAt_id r).mul ((Real.hasDerivAt_cosh (f r)).comp r df.hasDerivAt)).deriv
   simpa only [Pi.mul_def,Function.comp_def,_root_.id_def,one_mul,mul_assoc] using e

private theorem tod6_true_meridian_at_one_positive_radius_keeps_its_same_spacelike_square_in_the_actual_receiving_metric
 (C:E≃L[ℝ]R4)(G:ℝ→Cov2)(s:ℕ→ℝ)(s₀:ℝ)(sc:Tendsto s atTop (𝓝 s₀))(p:P)
 (t d:ℕ→ℝ)(t₀ d₀:ℝ)(tc:Tendsto t atTop (𝓝 t₀))(dc:Tendsto d atTop (𝓝 d₀))
 (gc:∀i j:Ix4,ContinuousAt (fun q:ℝ×E=>G q.1 q.2 i j) (s₀,tod6_true_meridian_event C p t₀))
 (leg:∀ᶠ n in atTop,0≤chartB (G (s n)) (tod6_true_meridian_event C p (t n))
   (tod6_true_meridian_leg C p.1 (t n) (d n)) (tod6_true_meridian_leg C p.1 (t n) (d n))):
 0≤chartB (G s₀) (tod6_true_meridian_event C p t₀) (tod6_true_meridian_leg C p.1 t₀ d₀) (tod6_true_meridian_leg C p.1 t₀ d₀):=by
 let z:=fun n=>tod6_true_meridian_event C p (t n)
 let z₀:=tod6_true_meridian_event C p t₀
 let a:=fun n=>tod6_true_meridian_leg C p.1 (t n) (d n)
 let a₀:=tod6_true_meridian_leg C p.1 t₀ d₀
 have sh:=Real.continuous_sinh.continuousAt.tendsto.comp tc
 have ch:=Real.continuous_cosh.continuousAt.tendsto.comp tc
 have rc:Tendsto (fun _:ℕ=>p.1) atTop (𝓝 p.1):=tendsto_const_nhds
 have zc:Tendsto z atTop (𝓝 z₀):=C.symm.continuous.continuousAt.tendsto.comp
   ((rc.mul sh).prodMk_nhds ((rc.mul ch).prodMk_nhds (tendsto_const_nhds (x:=p.2))))
 have ac:Tendsto a atTop (𝓝 a₀):=C.symm.continuous.continuousAt.tendsto.comp
   ((sh.add ((rc.mul ch).mul dc)).prodMk_nhds ((ch.add ((rc.mul sh).mul dc)).prodMk_nhds (tendsto_const_nhds (x:=(0:Ω)))))
 have co(i j:Ix4):Tendsto (fun n=>G (s n) (z n) i j) atTop (𝓝 (G s₀ z₀ i j)):=(gc i j).tendsto.comp (sc.prodMk_nhds zc)
 have vc(i:Ix4):Tendsto (fun n=>a n i) atTop (𝓝 (a₀ i)):=(axisRead i).continuous.continuousAt.tendsto.comp ac
 have price:=actualGraph_tilted_same_physical_lapse_pairing_limit (fun n=>G (s n)) (G s₀) z z₀ a a a₀ a₀ co vc vc
 have pos:=le_of_tendsto price (leg.mono (fun n hn=>neg_nonpos.mpr hn))
 exact neg_nonpos.mp pos

/-- At a nondegenerate end the single smooth limit on the punctured collar is
already a graph in the true regular spatial radius, on a whole half-room of
radius δ/2 at all angular points. The radial spacelike test is passed to the
limit from the actual filling sequence; no limiting section in spacetime,
inverse meridian, or pre-existing regular graph is supplied. -/
theorem c30rTod6_one_punctured_comparison_limit_of_genuine_finite_regional_fillings_already_produces_a_single_smooth_regular_half_graph_at_every_angle_before_reflection
 (C:E≃L[ℝ]R4)(G:ℝ→Cov2)(s:ℕ→ℝ)(s₀:ℝ)(sc:Tendsto s atTop (𝓝 s₀))
 (O:Set Ω)(Oo:IsOpen O)(δ B:ℝ)(dp:0<δ)(bp:0≤B)(t:ℕ→P→ℝ)(w:P→ℝ):
 let U:Set P:=Ioo (0:ℝ) δ×ˢO
 let X:=fun p:P=>p.1*Real.cosh (w p)
 let W:=fun p:P=>p.1*Real.sinh (w p)
 let Z:=fun (a:P→ℝ)(p:P)=>C.symm (p.1*Real.sinh (a p),p.1*Real.cosh (a p),p.2)
 let V:=fun (a:P→ℝ)(p:P)=>C.symm (Real.sinh (a p)+p.1*Real.cosh (a p)*deriv (fun z=>a (z,p.2)) p.1,
                Real.cosh (a p)+p.1*Real.sinh (a p)*deriv (fun z=>a (z,p.2)) p.1,(0:Ω))
 ContDiffOn ℝ ∞ w U→
 (∀p∈U,Tendsto (fun n=>t n p) atTop (𝓝 (w p)) ∧
  Tendsto (fun n=>deriv (fun z=>t n (z,p.2)) p.1) atTop (𝓝 (deriv (fun z=>w (z,p.2)) p.1)))→
 (∀p∈U,∀ᶠ n in atTop,|t n p|≤B ∧ 0≤chartB (G (s n)) (Z (t n) p) (V (t n) p) (V (t n) p))→
 (∀p∈U,∀i j:Ix4,ContinuousAt (fun q:ℝ×E=>G q.1 q.2 i j) (s₀,Z w p))→
 (∀p∈U,chartB (G s₀) (Z w p) (C.symm (1,0,0)) (C.symm (1,0,0))<0)→
 let Upos:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
 ∃ρ v:P→ℝ,ContDiffOn ℝ ∞ ρ Upos ∧ ContDiffOn ℝ ∞ v Upos ∧
   (∀p∈Upos,(ρ p,p.2)∈U ∧ X (ρ p,p.2)=p.1 ∧ v p=W (ρ p,p.2) ∧
        |v p|≤(1-Real.exp (-2*B))*p.1 ∧ (∀ a ∈ Ioo (0 : ℝ) δ, X (a,p.2) = p.1 → a = ρ p)) ∧
   ∀p∈U,0<deriv (fun r=>X (r,p.2)) p.1:=by
 intro U X W Z V ws lim obs gc time Upos
 let B₀:=fun z:R4=>(chartB (G s₀) (C.symm z)).bilinearComp C.symm.toContinuousLinearMap C.symm.toContinuousLinearMap
 have Uo:IsOpen U:=isOpen_Ioo.prod Oo
 have bounded:∀p∈U,|w p|≤B:=fun p hp=>le_of_tendsto (lim p hp).1.abs ((obs p hp).mono (fun _ hn=>hn.1))
 apply c30rTod5_the_same_finite_spacelike_meridian_regraphs_in_its_own_regular_radius_on_a_whole_positive_half_room O Oo δ B dp bp w B₀ ws bounded time
 intro p hp
 let f:ℝ→ℝ:=fun y=>w (y,p.2)
 have df:DifferentiableAt ℝ f p.1:=by
   have l:HasDerivAt (fun r:ℝ=>(r,p.2)) (1,0) p.1:=(hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
   exact ((ws.contDiffAt (Uo.mem_nhds (show (p.1,p.2)∈U from hp))).differentiableAt (by simp)).comp p.1 l.differentiableAt
 obtain ⟨dw,dx⟩:=tod6_true_meridian_two_radial_derivatives f p.1 df
 change 0≤chartB (G s₀) (Z w p)
    (C.symm (deriv (fun y:ℝ=>y*Real.sinh (f y)) p.1,deriv (fun y:ℝ=>y*Real.cosh (f y)) p.1,0))
    (C.symm (deriv (fun y:ℝ=>y*Real.sinh (f y)) p.1,deriv (fun y:ℝ=>y*Real.cosh (f y)) p.1,0))
 rw [dw,dx]
 exact tod6_true_meridian_at_one_positive_radius_keeps_its_same_spacelike_square_in_the_actual_receiving_metric C G s s₀ sc p
   (fun n=>t n p) (fun n=>deriv (fun z=>t n (z,p.2)) p.1) (w p) (deriv f p.1)
   (lim p hp).1 (lim p hp).2 (gc p hp) ((obs p hp).mono (fun _ hn=>hn.2))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_punctured_comparison_limit_of_genuine_finite_regional_fillings_already_produces_a_single_smooth_regular_half_graph_at_every_angle_before_reflection
