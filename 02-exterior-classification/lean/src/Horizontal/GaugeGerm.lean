import C30RSeatHorizontalGauge

namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

/-- On a refinement of a physical chart, no new graph, primitive or
field equation is assumed. The spatial potential is constructed from
the difference of the two actual curls. Its time shift is a
diffeomorphism germ with inverse the negative time shift. -/
theorem c30rComparePrimitiveGerms (Ω U : Set SpaceTimeModel) (o : SpaceTimeModel)
    (uo : IsOpen U) (uc : Convex ℝ U) (ho : o∈U) (sub : U⊆Ω)
    (g : Cov2) (A Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (s t : ℝ) (ct : Real.cos t=s) (w v : SpaceTimeModel→V4)
    (ws : ∀ i,ContDiffOn ℝ ∞ (fun x=>w x i) U) (vs : ∀ i,ContDiffOn ℝ ∞ (fun x=>v x i) U)
    (wn : ∀ x∈U,w x 0=1-(registeredAngleDenPoly A).eval x s)
    (cn : ∀ x∈U,v x 0=w x 0)
    (cc : ∀ x∈U,∀ i j,realExteriorChart v x i j=realExteriorChart w x i j)
    (GS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>registeredAngleMetric g A (fun _=>w) t y i j) Ω)
    (FS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>registeredAngleFirst A Φ F H (fun _=>w) t y i j) Ω)
    (HS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>registeredAngleSecond A H (fun _=>w) t y i j) Ω) :
    let G := fun (b : SpaceTimeModel→V4)=>registeredAngleMetric g A (fun _=>b) t
    let P := fun (b : SpaceTimeModel→V4)=>registeredAngleFirst A Φ F H (fun _=>b) t
    let R := fun (b : SpaceTimeModel→V4)=>registeredAngleSecond A H (fun _=>b) t
    ∃ ζ : SpaceTimeModel→ℝ, ζ o=0 ∧ ContDiffOn ℝ ∞ ζ U ∧
      translationInvariantOn (eAxis 0) ζ U ∧ (∀ x∈U,HasFDerivAt ζ (c30rGaugeOne (v x-w x)) x) ∧
      ∀ᶠ x in 𝓝 o, x∈U ∧ c30rTimeShift ζ x∈U ∧
        c30rTimeShift (fun y=> -ζ y) (c30rTimeShift ζ x)=x ∧
        (actualChartJacobian (c30rTimeShift ζ) x).det=1 ∧
        (registeredChiParameter A x s≠0 →
        G v x=actualCoordinatePull (c30rTimeShift ζ) (G w) x ∧
        P v x=pullActualTwo (fun a i=>(actualChartJacobian (c30rTimeShift ζ) x a i:ℂ)) (P w (c30rTimeShift ζ x)) ∧
        R v x=pullActualTwo (fun a i=>(actualChartJacobian (c30rTimeShift ζ) x a i:ℂ)) (R w (c30rTimeShift ζ x))) := by
  intro G P R
  have curl (x : SpaceTimeModel) (hx : x∈U) :
      dOne (dChartOne (fun z=>realToComplexSlot (v z)) x)=dOne (dChartOne (fun z=>realToComplexSlot (w z)) x) := by
    funext i j
    rw [actual_realEmb_exterior v x (fun k=>((vs k x hx).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)),
      actual_realEmb_exterior w x (fun k=>((ws k x hx).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp))]
    exact congrArg ((↑) : ℝ→ℂ) (cc x hx i j)
  obtain ⟨ζ,zo,zs,zt,zd⟩ := c30rOverlapPotential U uo uc o ho w v ws vs cn curl
  have fix : c30rTimeShift ζ o=o := by simp [c30rTimeShift,zo]
  have cont : ContinuousAt (c30rTimeShift ζ) o := continuousAt_id.add ((zd o ho).continuousAt.smul continuousAt_const)
  have ref : ∀ᶠ x in 𝓝 o, c30rTimeShift ζ x∈U := cont (by rw [fix]; exact uo.mem_nhds ho)
  refine ⟨ζ,zo,zs,zt,zd,?_⟩
  filter_upwards [uo.mem_nhds ho,ref] with x hx hY
  let Y := c30rTimeShift ζ
  let J := actualChartJacobian Y x
  have jform : J=1+rankTerm stationTime (v x-w x) := c30rTimeShift_jacobian ζ _ x (zd x hx)
  have zT : (∑ i,stationTime i*(v x-w x) i)=0 := by simp [stationTime,ite_mul,Pi.sub_apply,cn x hx]
  have inv : c30rTimeShift (fun y=> -ζ y) (Y x)=x := by
    change (x+ζ x • eAxis 0)+(-ζ (Y x)) • eAxis 0=x
    rw [show ζ (Y x)=ζ x from zt _ x hx hY,neg_smul]; abel
  refine ⟨hx,hY,inv,(show J.det=1 by rw [jform,actual_basicGauge_determinant_one _ _ zT]),?_⟩
  intro regular
  have D : registeredAngleD A t x=(registeredAngleDenPoly A).eval x s := by
    rw [actual_registered_den_poly_eval]
    change Complex.normSq (denominator (A x) ((Real.cos t:ℝ):ℂ))=_
    rw [ct]; rfl
  have dn : registeredAngleD A t x≠0 := by
    rw [D,actual_registered_den_poly_eval]
    exact (Complex.normSq_pos.mpr regular).ne'
  have norm : (∑ i,stationTime i*w x i)=1-registeredAngleD A t x := by simp [stationTime,ite_mul,D,wn x hx]
  have gstat : G w (Y x)=G w x := by ext i j; exact GS i j _ x (sub hx) (sub hY)
  have pstat : P w (Y x)=P w x := by funext i j; exact FS i j _ x (sub hx) (sub hY)
  have rstat : R w (Y x)=R w x := by funext i j; exact HS i j _ x (sub hx) (sub hY)
  refine ⟨?_,?_,?_⟩
  · change actualRankMetric (g x) stationTime (v x) (registeredAngleD A t x)=J.transpose*G w (Y x)*J
    rw [gstat,jform]
    have eq := actual_added_primitive_metric_is_gauge (g x) stationTime (w x) (v x-w x) _ dn norm
    rwa [show w x+(v x-w x)=v x by abel] at eq
  · change P v x=pullActualTwo (fun a i=>(J a i:ℂ)) (P w (Y x))
    rw [pstat,jform]; exact c30rTwoField_shift stationTime (w x) (v x) _ _ _ dn norm
  · change R v x=pullActualTwo (fun a i=>(J a i:ℂ)) (R w (Y x))
    rw [rstat,jform]; exact c30rTwoField_shift stationTime (w x) (v x) _ _ _ dn norm

#print axioms c30rComparePrimitiveGerms
end
end EMClassification.Tod3.ChartCovariance
