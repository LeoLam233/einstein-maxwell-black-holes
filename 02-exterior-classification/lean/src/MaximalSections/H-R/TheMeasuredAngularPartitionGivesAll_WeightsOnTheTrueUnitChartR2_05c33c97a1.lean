import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.Tod4
open Set Topology Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

/-- A continuous Hilbert weight on the real written angular chart, zero
outside the support of its own physical partition term. -/
structure C30RTod5SamePhysicalCompactAngularWeight (S:Set Ω) (q:Ω→ℝ):Prop where
  continuous : Continuous q
  compact : HasCompactSupport q
  within : tsupport q⊆S
  bound : ∃ B≥0,∀x,|q x|≤B

/-- The genuine density and cutoff are shared by the two Cholesky
columns of the original dual metric, and by their two contractions
with the actual drift covector. The square root of the cutoff need
only be continuous: subsequent derivatives fall on the full smooth
weight in the physical weak identity, never on this factor. -/
theorem c30rTod5_the_true_physical_partition_produces_continuous_compact_weights_for_both_gradient_and_drift_L2_columns
    (O:Set Ω)(Oo:IsOpen O)(χ ρ a b c h k:Ω→ℝ)
    (χc:Continuous χ)(χk:HasCompactSupport χ)(χs:tsupport χ⊆O)
    (ρc:ContinuousOn ρ O)(ac:ContinuousOn a O)(bc:ContinuousOn b O)(cc:ContinuousOn c O)
    (hc:ContinuousOn h O)(kc:ContinuousOn k O)
    (piv:∀x∈O,0<a x ∧ 0<c x-(b x)^2/a x) :
    let s:=fun x=>Real.sqrt (χ x*ρ x)
    let v:=fun x=>Real.sqrt (a x)
    let w:=fun x=>b x/Real.sqrt (a x)
    let e:=fun x=>Real.sqrt (c x-(b x)^2/a x)
    C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) (fun x=>s x*v x) ∧
    C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) (fun x=>s x*w x) ∧
    C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) (fun x=>s x*e x) ∧
    C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) (fun x=>s x*(v x*h x+w x*k x)) ∧
    C30RTod5SamePhysicalCompactAngularWeight (tsupport χ) (fun x=>s x*(e x*k x)) := by
  classical
  intro s v w e
  let C:=tsupport χ
  have ck:IsCompact C:=χk
  have sc:ContinuousOn s O:=Real.continuous_sqrt.comp_continuousOn (χc.continuousOn.mul ρc)
  have vc:ContinuousOn v O:=Real.continuous_sqrt.comp_continuousOn ac
  have we:∀x∈O,v x≠0:=fun x hx=>(Real.sqrt_pos.2 (piv x hx).1).ne'
  have wc:ContinuousOn w O:=bc.div vc we
  have ec:ContinuousOn e O:=Real.continuous_sqrt.comp_continuousOn
    (cc.sub ((bc.pow 2).div ac (fun x hx=>(piv x hx).1.ne')))
  have take(q:Ω→ℝ)(qo:ContinuousOn q O):
      C30RTod5SamePhysicalCompactAngularWeight C (fun x=>s x*q x) := by
    let F:=fun x=>s x*q x
    have z(x:Ω)(hx:x∉C):F x=0:=by
      have χz:χ x=0:=image_eq_zero_of_notMem_tsupport hx
      simp [F,s,χz]
    have fo:ContinuousOn F O:=sc.mul qo
    have fc:Continuous F:=by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases xo:x∈O
      · exact fo.continuousAt (Oo.mem_nhds xo)
      · have eq:F=ᶠ[𝓝 x] (fun _=>0):=by
          filter_upwards [ck.isClosed.isOpen_compl.mem_nhds (fun h=>xo (χs h))] with y hy
          exact z y hy
        exact (continuousAt_congr eq).2 continuous_const.continuousAt
    have inc:tsupport F⊆C:=closure_minimal (fun x hx=>by
      by_contra out
      exact hx (z x out)) ck.isClosed
    obtain ⟨B,hB⟩:=ck.exists_bound_of_continuousOn (fc.continuousOn : ContinuousOn F C)
    refine ⟨fc,ck.of_isClosed_subset isClosed_closure inc,inc,max 0 B,le_max_left _ _,?_⟩
    intro x
    by_cases xx:x∈C
    · exact (by simpa only [Real.norm_eq_abs] using hB x xx : |F x|≤B).trans (le_max_right _ _)
    · change |F x|≤max 0 B
      rw [z x xx,abs_zero]
      exact le_max_left _ _
  exact ⟨take v vc,take w wc,take e ec,take _ ((vc.mul hc).add (wc.mul kc)),take _ (ec.mul kc)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_partition_produces_continuous_compact_weights_for_both_gradient_and_drift_L2_columns