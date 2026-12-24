import TOD2_WEDGE_ACTUAL_ANCHORED_PHASE_SCALED_PATH_R5
import TOD2_WEDGE_ACTUAL_ANCHORED_VOL_TAIL_UNIQUE_R8

/-! Construct the actual positive arc in the shared fixed
time box from the true graph and its two actual first
jets. Its integral equation comes from the same native
Hessian ODE, not from a prescribed ambient extension. -/
namespace EMClassification
open Set Filter Function GeodesicPath MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4810
set_option maxHeartbeats 4480000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))
local notation "V" => (X×X×J)

theorem norm_actual_wedge_true_anchored_arc_integral_equation
    (a:E→ℝ) (S:Set E) (cs:Convex ℝ S) (top C:ℝ)
    (lip:∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (p q:X) (hp:p.1∈S) (hq:q∈originalWedgeEpigraph a S top)
    (pTop:p.2<top) (inward:C*‖p.1-q.1‖<p.2-q.2)
    (f:X→ℝ) (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (Freg:ContDiff ℝ 2 F)
    (reg:∀x∈originalWedgeEpigraph a S top,DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (fderiv ℝ f) x)
    (hessian:∀x∈originalWedgeEpigraph a S top,
      fderiv ℝ (fderiv ℝ f) x=F (x,normOriginalWedgeFirstJet f x))
    (T:ℝ) (hT:0<T) :
    let G := normWedgeAnchoredAutonomousHessian F
    let Gc := (norm_actual_wedge_anchored_autonomous_C2 F Freg).continuous
    let I := normWedgeAnchoredPhaseStart T (p,q,normOriginalWedgeFirstJet f p)
    ∃u:C(TimeBox T,V),
      (∀t:TimeBox T,0≤t.val→u t=normWedgeActualRescaledPath T p q f t.val) ∧
      (∀t:TimeBox T,0≤t.val→u t=I+pathPrimitiveCLM T hT.le (pathPostcompose G Gc u) t) ∧
      (u ⟨T,⟨by linarith only [hT],le_rfl⟩⟩).2.2=normOriginalWedgeFirstJet f q := by
  intro G Gc I
  let P := normWedgeActualRescaledPath T p q f
  have r (t:ℝ) (ht:t∈Icc (0:ℝ) T) : HasDerivAt P (G (P t)) t :=
    norm_actual_wedge_rescaled_physical_phase_solves_same_ODE a S cs top C lip p q hp hq pTop inward f F reg hessian T hT t ht
  have c : ContinuousOn P (Icc (0:ℝ) T) := fun t ht=>(r t ht).continuousAt.continuousWithinAt
  let L : TimeBox T→ℝ := fun t=>max 0 t.val
  have Lc : Continuous L := continuous_const.max continuous_subtype_val
  have Lrange (t:TimeBox T) : L t∈Icc (0:ℝ) T := ⟨le_max_left _ _,max_le hT.le t.property.2⟩
  let u : C(TimeBox T,V) := ⟨P ∘ L,c.comp_continuous Lc Lrange⟩
  have read (t:TimeBox T) (h:0≤t.val) : u t=P t.val := by
    change P (max 0 t.val)=P t.val
    rw [max_eq_right h]
  have ph := norm_actual_wedge_rescaled_path_initial_and_terminal T hT.ne' p q f
  refine ⟨u,read,?_,?_⟩
  · intro t ht
    have dc : ContinuousOn (fun y=>G (P y)) (Icc (0:ℝ) T) := Gc.comp_continuousOn c
    have hI : IntervalIntegrable (fun y=>G (P y)) volume 0 t.val := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact dc.mono (fun y hy=>⟨hy.1,hy.2.trans t.property.2⟩)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy=>r y (by
        rw [uIcc_of_le ht] at hy
        exact ⟨hy.1,hy.2.trans t.property.2⟩)) hI
    have eq : (∫s in (0:ℝ)..t.val,clampPath T hT.le (pathPostcompose G Gc u) s)=
        ∫s in (0:ℝ)..t.val,G (P s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      have Q : clampTime T hT.le s=⟨s,(neg_nonpos.mpr hT.le).trans hs.1,hs.2.trans t.property.2⟩ :=
        clampTime_eq_of_mem T hT.le (⟨s,(neg_nonpos.mpr hT.le).trans hs.1,hs.2.trans t.property.2⟩:TimeBox T)
      change G (u (clampTime T hT.le s))=G (P s)
      rw [Q,read _ hs.1]
    change u t=I+(∫s in (0:ℝ)..t.val,clampPath T hT.le (pathPostcompose G Gc u) s)
    have eqI : P 0=I := ph.1
    rw [eq,e,read _ ht,←eqI]
    abel
  · let t : TimeBox T := ⟨T,⟨by linarith only [hT],le_rfl⟩⟩
    change (u t).2.2=_
    rw [read t hT.le]
    exact ph.2

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_true_anchored_arc_integral_equation
