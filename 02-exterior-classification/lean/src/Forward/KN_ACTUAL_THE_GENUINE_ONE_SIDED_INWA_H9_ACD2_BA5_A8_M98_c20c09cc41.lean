import integration_tod3.StationaryPrimitiveSmoothIntegral
import integration_tod3.StationaryActualOriginalRegularity
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Tod4 StationaryPrimitive StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel

def knActualOneSidedPotentialByInwardTranslation (u:E→ℝ) (A:E→E→L[ℝ]ℝ) (v x:E):ℝ:=
  u (x+v)-∫t in (0:ℝ)..1,A (x+t • v) v

theorem kn_actual_any_one_sided_original_potential_with_a_smooth_ambient_differential_extends_by_its_true_primitive_values_across_a_fixed_physical_inward_collar_without_any_assumed_boundary_trace
    (U V W:Set E) (OU:IsOpen U) (OV:IsOpen V) (OW:IsOpen W) (sub:V⊆U)
    (u:E→ℝ) (A:E→E→L[ℝ]ℝ) (v:E) (asmooth:ContDiffOn ℝ ∞ A U)
    (du:∀x∈V,HasFDerivAt u (A x) x)
    (far:∀x∈W,x+v∈V) (strip:∀x∈W,∀t∈Icc (0:ℝ) 1,x+t • v∈U)
    (side:∀x∈W,x∈V→∀t∈Icc (0:ℝ) 1,x+t • v∈V):
    let F:=knActualOneSidedPotentialByInwardTranslation u A v
    ContDiffOn ℝ ∞ F W ∧ Set.EqOn F u (W∩V) ∧
      ∀x∈W∩V,fderiv ℝ F x=A x:=by
  intro F
  have interior:ContDiffOn ℝ ∞ u V:=by
    apply actual_chart_scalar_smooth_from_partial u V OV (fun x hx=>(du x hx).differentiableAt)
    intro i
    have reg:ContDiffOn ℝ ∞ (fun y=>A y (eAxis i)) V:=(asmooth.mono sub).clm_apply contDiffOn_const
    apply reg.congr
    intro y hy
    change fderiv ℝ u y (eAxis i)=A y (eAxis i)
    rw [(du y hy).fderiv]
  let ev:=fun p:E×ℝ=>p.1+p.2 • v
  let T:=ev ⁻¹' U
  have es:ContDiff ℝ ∞ ev:=contDiff_fst.add (contDiff_snd.smul contDiff_const)
  have openT:IsOpen T:=OU.preimage es.continuous
  let B:=fun p:E×ℝ=>A (ev p) v
  have bs:ContDiffOn ℝ ∞ B T:=(asmooth.comp es.contDiffOn (fun _ h=>h)).clm_apply contDiffOn_const
  have UXT:W×ˢ Icc (0:ℝ) 1⊆T:=fun p hp=>strip p.1 hp.1 p.2 hp.2
  have integral:ContDiffOn ℝ ∞ (fun x=>∫t in (0:ℝ)..1,B (x,t)) W:=by
    apply contDiffOn_infty.mpr
    intro k
    exact actual_interval_integral_contDiffOn k B W T OW openT UXT (bs.of_le (by simp))
  have sf:ContDiffOn ℝ ∞ F W:=(interior.comp (contDiff_id.add contDiff_const).contDiffOn far).sub integral
  have same:Set.EqOn F u (W∩V):=by
    intro x hx
    let l:=fun t:ℝ=>x+t • v
    have dl(t:ℝ):HasDerivAt l v t:=by
      change HasDerivAt (fun s:ℝ=>x+s • v) v t
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have der(t:ℝ) (ht:t∈uIcc (0:ℝ) 1):HasDerivAt (fun s=>u (l s)) (A (l t) v) t:=by
      rw [uIcc_of_le zero_le_one] at ht
      exact (du _ (side x hx.1 hx.2 t ht)).comp_hasDerivAt t (dl t)
    have integrable:IntervalIntegrable (fun t=>A (l t) v) volume (0:ℝ) 1:=by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      apply (asmooth.continuousOn.clm_apply continuousOn_const).comp
      · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      · exact fun t ht=>strip x hx.1 t ht
    have Z:=intervalIntegral.integral_eq_sub_of_hasDerivAt der integrable
    change (∫t in (0:ℝ)..1,A (x+t • v) v)=u (x+(1:ℝ) • v)-u (x+(0:ℝ) • v) at Z
    simp only [one_smul,zero_smul,add_zero] at Z
    change u (x+v)-(∫t in (0:ℝ)..1,A (x+t • v) v)=u x
    rw [Z];ring
  refine ⟨sf,same,?_⟩
  intro x hx
  have germ:F=ᶠ[𝓝 x]u:=by
    filter_upwards [(OW.inter OV).mem_nhds hx] with y hy
    exact same hy
  exact germ.fderiv_eq.trans (du x hx.2).fderiv

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_any_one_sided_original_potential_with_a_smooth_ambient_differential_extends_by_its_true_primitive_values_across_a_fixed_physical_inward_collar_without_any_assumed_boundary_trace
