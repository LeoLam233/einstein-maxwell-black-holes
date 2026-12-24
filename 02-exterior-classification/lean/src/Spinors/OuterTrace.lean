import integration_tod3.PairedFluxBoundary
import integration_tod3.SpinSmoothEnergyActual
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Original C30R L4806–4815, L4939–4946. Subtract the two actual
outer trace densities before exhaustion; neither growing normal
derivative is required to have a finite limit. -/
namespace EMClassification.Tod3.SpinRigidity

open Filter
open scoped Topology
open EMClassification.Tod3.PairedGeometry
open EMClassification.Tod3.SpinRegularization

noncomputable section

theorem zero_times_bounded {ι : Type*} {l : Filter ι} {a b : ι→ℝ} {C : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : ∀ᶠ x in l, |b x|≤C) :
    Tendsto (fun x=>a x*b x) l (𝓝 0) := by
  let M := |C|+1
  have Mp : 0<M := by unfold M; linarith only [abs_nonneg C]
  have CM : C≤M := by unfold M; linarith only [le_abs_self C]
  apply Metric.tendsto_nhds.mpr
  intro ε εp
  have P : 0<ε/M := div_pos εp Mp
  have h := Metric.tendsto_nhds.mp ha (ε/M) P
  filter_upwards [h,hb] with x xa xb
  rw [Real.dist_eq,sub_zero,abs_mul]
  rw [Real.dist_eq,sub_zero] at xa
  exact (mul_le_mul_of_nonneg_left (xb.trans CM) (abs_nonneg _)).trans_lt
    (by simpa [mul_comm] using (lt_div_iff₀ Mp).mp xa)

theorem outer_scalar_trace_cancel {ι : Type*} {F : Filter ι}
    {v₂ w₂ t EStar Z Λ dΛ : ι→ℝ} {Cp Cm : ℝ}
    (hv : Tendsto v₂ F atTop) (hw : Tendsto w₂ F (𝓝 0))
    (nn : ∀ᶠ x in F,0≤v₂ x+w₂ x) (ht : ∀ᶠ x in F,t x≤4/5)
    (test : Tendsto (fun x=>v₂ x-Λ x) F (𝓝 0))
    (ep : ∀ᶠ x in F,|EStar x-Z x/2|≤Cp) (em : ∀ᶠ x in F,|EStar x+Z x/2|≤Cm)
    (phys : Tendsto (fun x=>Λ x*(EStar x-Z x/2)-dΛ x) F (𝓝 0)) :
    Tendsto (fun x=>pairedNormalFlux (v₂ x) (w₂ x) (t x) (EStar x) (Z x)-2*dΛ x) F (𝓝 0) := by
  have scan := outer_flux_first_eventually hv hw nn ht (EStar:=EStar) (Z:=Z)
  have aa := zero_times_bounded test ep
  have bb := zero_times_bounded hw em
  have L := ((aa.add phys).sub bb).const_mul 2
  have L' : Tendsto (fun x=>2*((v₂ x-Λ x)*(EStar x-Z x/2)+(Λ x*(EStar x-Z x/2)-dΛ x)-
        w₂ x*(EStar x+Z x/2))) F (𝓝 0) := by simpa using L
  refine L'.congr' ?_
  filter_upwards [scan] with x h
  rw [h]
  ring

theorem original_growing_regularizer_trace {Λ τ dΛ : ℝ} (lp : 0<Λ) :
    |(1/(f (Λ^2) τ)^2)*(2*Λ*dΛ)-2*dΛ|≤(τ/Λ)^2*|dΛ| := by
  let Z := Real.sqrt (Λ^2+τ^2)
  have zp : 0<Z := Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos lp,sq_nonneg τ])
  have w : Λ≤Z := by
    change Λ≤Real.sqrt (Λ^2+τ^2)
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have zdef : Z^2=Λ^2+τ^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have e : 1-Λ/Z=τ^2/(Z*(Z+Λ)) := by
    field_simp [zp.ne',(add_pos zp lp).ne']
    nlinarith only [zdef]
  have coef : (2:ℝ)*(1-Λ/Z)≤(τ/Λ)^2 := by
    rw [e,div_pow]
    have d : 2*Λ^2≤Z*(Z+Λ) := by
      have h := mul_le_mul_of_nonneg_left w lp.le
      nlinarith only [h,zdef,sq_nonneg τ]
    have c := div_le_div_of_nonneg_left (sq_nonneg τ) (show 0<2*Λ^2 by positivity) d
    linarith only [show 2*(τ^2/(2*Λ^2))=τ^2/Λ^2 by ring,mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤2)]
  rw [source_f_square]
  change |(1/Z)*(2*Λ*dΛ)-2*dΛ|≤_
  have q : (1/Z)*(2*Λ*dΛ)-2*dΛ = -(2*(1-Λ/Z))*dΛ := by ring
  rw [q,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((div_le_iff₀ zp).2 (by simpa using w))))]
  exact mul_le_mul_of_nonneg_right coef (abs_nonneg _)

#print axioms outer_scalar_trace_cancel
#print axioms original_growing_regularizer_trace

end
end EMClassification.Tod3.SpinRigidity
