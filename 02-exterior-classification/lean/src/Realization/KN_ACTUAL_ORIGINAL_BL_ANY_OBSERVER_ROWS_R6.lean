import TOD2_REALIZATION_KN_ACTUAL_CUSTOM_NATIVE_OBSERVER_TRUE_VELOCITY_R2
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6

/-! On the whole original BL exterior, a true smooth joint curve
can realize any three smooth time, radial and rotation slots.
The exponential radial parametrization never leaves r>r+,
even for an arbitrary finite initial radial velocity. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_BL_smooth_rows_have_one_continuous_observer
    (P:Parameters) :
    let X:=KNExteriorCarrier P
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ (c b a:X→ℝ),ContMDiff STModel RModel ∞ c→ContMDiff STModel RModel ∞ b→
      ContMDiff STModel RModel ∞ a→
      ∃ V:(x:X)→TVec x,ContinuousDirection V ∧
        ∀x:X,knActualNativeBLVelocity P x (V x)=
          ((c x,b x),fun j=>a x*actualAxisTangent x.2.2.val j) := by
  intro X
  let U:=knExteriorOpenRadial P
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀ (c b a:X→ℝ),_
  intro c b a C B A
  let I:=RModel.prod STModel
  let s:=fun x:X=>x.2.1.val-outer P
  let r:=fun p:ℝ×X=>outer P+s p.2*Real.exp ((b p.2/s p.2)*p.1)
  have sp (x:X):0<s x:=sub_pos.mpr x.2.1.property
  have S : ContMDiff STModel RModel ∞ s :=
    (kn_actual_native_observations_smooth_in_published_atlas P 1).sub contMDiff_const
  have Rp(p:ℝ×X):r p∈U := by
    change outer P<outer P+s p.2*Real.exp ((b p.2/s p.2)*p.1)
    linarith only [mul_pos (sp p.2) (Real.exp_pos ((b p.2/s p.2)*p.1))]
  have R0 (x:X):r (0,x)=x.2.1.val := by simp [r,s]
  have RC : ContMDiff I RModel ∞ r := by
    have Z : ContMDiff I RModel ∞ (fun p:ℝ×X=>(b p.2/s p.2)*p.1) := by
      intro p
      have trivInv : ContDiffAt ℝ ∞ (fun t:ℝ=>t⁻¹) (s p.2) := by
        rw [show (fun t:ℝ=>t⁻¹)=((fun _:ℝ=>(1:ℝ))/(id:ℝ→ℝ)) by
          funext t
          exact (one_div t).symm]
        exact contDiffAt_const.div contDiffAt_id (sp p.2).ne'
      have inv : ContMDiffAt I RModel ∞ (fun x:ℝ×X=>(s x.2)⁻¹) p :=
        trivInv.contMDiffAt.comp p (S.comp contMDiff_snd).contMDiffAt
      have bP : ContMDiffAt I RModel ∞ (fun x:ℝ×X=>b x.2) p :=
        (B.comp contMDiff_snd).contMDiffAt
      have pP : ContMDiffAt I RModel ∞ (fun x:ℝ×X=>x.1) p :=
        contMDiff_fst.contMDiffAt
      rw [show (fun x:ℝ×X=>(b x.2/s x.2)*x.1) =
          ((fun x:ℝ×X=>b x.2) * (fun x:ℝ×X=>(s x.2)⁻¹)) * (fun x:ℝ×X=>x.1) by
        funext x
        simp only [Pi.mul_apply,div_eq_mul_inv]]
      exact (bP.mul inv).mul pP
    exact contMDiff_const.add ((S.comp contMDiff_snd).mul (Real.contDiff_exp.contMDiff.comp Z))
  have D (x:X):HasDerivAt (fun t:ℝ=>r (t,x)) (b x) 0 := by
    let q:=b x/s x
    have l : HasDerivAt (fun t:ℝ=>q*t) q 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul q
    have p := ((l.exp.const_mul (s x)).const_add (outer P))
    have H : s x*q=b x := by unfold q;field_simp [(sp x).ne']
    simpa only [mul_zero,Real.exp_zero,one_mul,H] using p
  obtain ⟨F,H⟩:=kn_actual_native_custom_physical_observer_has_continuous_direction_and_exact_rows
    U c b a r Rp C A RC R0 D
  exact ⟨_,F,H⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_BL_smooth_rows_have_one_continuous_observer
