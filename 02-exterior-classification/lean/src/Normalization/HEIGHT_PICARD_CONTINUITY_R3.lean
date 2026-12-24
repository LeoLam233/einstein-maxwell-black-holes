import TOD2_NORM_HEIGHT_ACTUAL_IMPLICIT_R3

/-! Local continuity of the actually selected radial lift.
Uniform integral contraction gives continuous dependence without
requiring bounded height derivatives on the complete exterior. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff NNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3700
local notation "X" => (ℝ×ℝ)

def heightPhysicalFamily (F : HeightPhase→ℝ) (h : Continuous F) (x : X) :
    C(Time×ℝ,ℝ) :=
  ⟨fun tv=>F (tv.1.val,(x,tv.2)),
    h.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd))⟩

theorem height_picard_definitional_integral
    (F : HeightPhase→ℝ) (h : Continuous F) (x : X) (y : HeightPath) :
    picard (heightPhysicalFamily F h x) y =
      heightVolterra (1:HeightPath) (GeodesicPath.pathPostcompose F h (heightLift (x,y))) := by
  apply ContinuousMap.ext
  intro t
  change (∫s in (0:ℝ)..t.val,integrand (heightPhysicalFamily F h x) y s)=
    (∫s in 0..t.val,(1:HeightPath) (ParallelIVP.clamp s)*
      (GeodesicPath.pathPostcompose F h (heightLift (x,y))) (ParallelIVP.clamp s))
  have e (s : ℝ) :
      integrand (heightPhysicalFamily F h x) y s=(1:HeightPath) (ParallelIVP.clamp s)*
      (GeodesicPath.pathPostcompose F h (heightLift (x,y))) (ParallelIVP.clamp s) := by
    unfold integrand
    simp only [ContinuousMap.one_apply,one_mul]
    change F ((ParallelIVP.clamp s).val,(x,y (ParallelIVP.clamp s)))=
      F (heightLift (x,y) (ParallelIVP.clamp s))
    rw [heightLift_apply]
  simp_rw [e]

theorem height_selected_fixed_paths_continuous
    (F : HeightPhase→ℝ) (h : ContDiff ℝ (1+1) F)
    (p : X) (Y : X→HeightPath)
    (H : ∀ᶠ x in 𝓝 p,ContractingWith (1/2:ℝ≥0) (picard (heightPhysicalFamily F h.continuous x)))
    (fixed : ∀ᶠ x in 𝓝 p,picard (heightPhysicalFamily F h.continuous x) (Y x)=Y x) :
    ContinuousAt Y p := by
  let B := fun x=>picard (heightPhysicalFamily F h.continuous x) (Y p)
  have c : ContinuousAt B p := by
    have e : B=fun x=>Y p-heightResidual F h.continuous (x,Y p) := by
      funext x
      dsimp only [B]
      rw [height_picard_definitional_integral]
      unfold heightResidual
      simp only [sub_sub_cancel]
    rw [e]
    exact continuousAt_const.sub ((heightResidual_contDiff_two F h).continuous.continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const))
  have bp : B p=Y p := fixed.self_of_nhds
  have budget : ∀ᶠ x in 𝓝 p,‖Y x-Y p‖≤2*‖B x-B p‖ := by
    filter_upwards [H,fixed] with x con fx
    have Q := con.toLipschitzWith.dist_le_mul (Y x) (Y p)
    simp only [dist_eq_norm,fx] at Q
    have q : ‖Y x-B x‖≤1/2*‖Y x-Y p‖ := by exact_mod_cast Q
    have t := norm_add_le (Y x-B x) (B x-Y p)
    rw [sub_add_sub_cancel] at t
    rw [bp]
    linarith only [q,t]
  have z : Tendsto (fun x=>‖B x-B p‖) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (c.tendsto.sub (tendsto_const_nhds (x:=B p))).norm
  have y : Tendsto (fun x=>‖Y x-Y p‖) (𝓝 p) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) budget
      (by simpa only [mul_zero] using z.const_mul 2)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr y

theorem height_global_selected_receives_same_implicit
    (F : HeightPhase→ℝ) (h : ContDiff ℝ (1+1) F)
    (p : X) (Y : X→HeightPath)
    (H : ∀ᶠ x in 𝓝 p,ContractingWith (1/2:ℝ≥0) (picard (heightPhysicalFamily F h.continuous x)))
    (fixed : ∀ᶠ x in 𝓝 p,picard (heightPhysicalFamily F h.continuous x) (Y x)=Y x)
    (small : timeIntegralBudget (heightVerticalSlope F
      ((contDiff_succ_iff_fderiv.mp h).2.2).continuous (p,Y p))<1) :
    ContDiffAt ℝ (1+1) Y p := by
  have eq : ∀ᶠ x in 𝓝 p,heightResidual F h.continuous (x,Y x)=0 := by
    filter_upwards [fixed] with x hx
    rw [height_picard_definitional_integral] at hx
    unfold heightResidual
    exact sub_eq_zero.mpr hx.symm
  exact height_selected_graph_receives_same_implicit F h (p,Y p) eq.self_of_nhds small Y
    (height_selected_fixed_paths_continuous F h p Y H fixed) rfl eq

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.height_picard_definitional_integral
#print axioms EMClassification.RadialLiftIVP.height_selected_fixed_paths_continuous
#print axioms EMClassification.RadialLiftIVP.height_global_selected_receives_same_implicit
