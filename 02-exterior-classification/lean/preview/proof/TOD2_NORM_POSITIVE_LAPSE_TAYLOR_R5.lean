import TOD2_NORM_RADIAL_KILLING_BOUND_R2
import NORMALIZATION_POSITIVE_NORM_GRADIENT_R2

/-! Use both signs of the actual positive lapse, with true
Taylor remainders from the Hessian along the same two segments.
In §2 this yields the sqrt(f) improvement, not merely O₂ of f. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4100
set_option maxHeartbeats 4400000

theorem norm_lapse_one_true_Taylor (f d dd : ℝ→ℝ) (u M : ℝ) (hu : 0≤u) (_hM : 0≤M)
    (hf : ContinuousOn f (Icc 0 u)) (hd : ContinuousOn d (Icc 0 u))
    (hdd : ContinuousOn dd (Icc 0 u))
    (a : ∀t∈Ioo (0:ℝ) u,HasDerivAt f (d t) t)
    (b : ∀t∈Ioo (0:ℝ) u,HasDerivAt d (dd t) t)
    (P : ∀t∈Icc (0:ℝ) u,|dd t|≤M) :
    |f u-f 0-u*d 0|≤M*u^2/2 := by
  have Q (v : ℝ) (hv : v∈Icc (0:ℝ) u) : ‖d v-d 0‖≤M*v := by
    have inc : Icc (0:ℝ) v⊆Icc 0 u := fun t ht=>⟨ht.1,ht.2.trans hv.2⟩
    have inc' : Ioo (0:ℝ) v⊆Ioo 0 u := fun t ht=>⟨ht.1,ht.2.trans_le hv.2⟩
    have q := norm_original_radial_fundamental_bound d dd (fun _=>M) hv.1
      (hd.mono inc) (hdd.mono inc) continuousOn_const (fun t ht=>b t (inc' ht))
      (fun t ht=>by rw [Real.norm_eq_abs];exact P t (inc ht))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using q
  let F := fun t=>f t-t*d 0
  let D := fun t=>d t-d 0
  have C : ContinuousOn F (Icc 0 u) := hf.sub (continuousOn_id.mul continuousOn_const)
  have cD : ContinuousOn D (Icc 0 u) := hd.sub continuousOn_const
  have e (t : ℝ) (ht : t∈Ioo (0:ℝ) u) : HasDerivAt F (D t) t := by
    have z : HasDerivAt (fun y:ℝ=>y*d 0) (d 0) t := by
      simpa using (hasDerivAt_id' t).mul_const (d 0)
    change HasDerivAt (f-(fun y:ℝ=>y*d 0)) (d t-d 0) t
    exact HasDerivAt.sub (a t ht) z
  have T := norm_original_radial_fundamental_bound F D (fun t=>M*t) hu C cD
    (continuousOn_const.mul continuousOn_id) e Q
  rw [intervalIntegral.integral_const_mul,integral_id] at T
  change ‖f u-u*d 0-(f 0-0*d 0)‖≤M*((u^2-0^2)/2) at T
  simp only [Real.norm_eq_abs,zero_mul,sub_zero,zero_pow (by decide : (2:ℕ)≠0)] at T
  have eq : f u-f 0-u*d 0=f u-u*d 0-f 0 := by ring
  rw [eq]
  exact T.trans_eq (by ring)

theorem norm_same_positive_lapse_sqrt_gradient (f d dd : ℝ→ℝ) (M : ℝ)
    (hM : 0<M) (hf0 : 0<f 0)
    (hD : let u := Real.sqrt (2*f 0/M)
      ContinuousOn f (Icc (-u) u) ∧ ContinuousOn d (Icc (-u) u) ∧
      ContinuousOn dd (Icc (-u) u) ∧
      (∀t∈Ioo (-u) u,HasDerivAt f (d t) t) ∧
      (∀t∈Ioo (-u) u,HasDerivAt d (dd t) t) ∧
      (∀t∈Icc (-u) u,|dd t|≤M) ∧ 0≤f u ∧ 0≤f (-u)) :
    |d 0|≤Real.sqrt (2*M*f 0) := by
  let u := Real.sqrt (2*f 0/M)
  have u0 : 0<u := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hf,hd,hdd,a,b,P,fp,fm⟩ := hD
  have inc : Icc (0:ℝ) u⊆Icc (-u) u := fun t ht=>⟨by linarith only [u0,ht.1],ht.2⟩
  have ic : Ioo (0:ℝ) u⊆Ioo (-u) u := fun t ht=>⟨by linarith only [u0,ht.1],ht.2⟩
  have plus := norm_lapse_one_true_Taylor f d dd u M u0.le hM.le
    (hf.mono inc) (hd.mono inc) (hdd.mono inc) (fun t ht=>a t (ic ht))
    (fun t ht=>b t (ic ht)) (fun t ht=>P t (inc ht))
  let F := fun t:ℝ=> f (-t)
  let D := fun t:ℝ=> -d (-t)
  let E := fun t:ℝ=> dd (-t)
  have negMap (t : ℝ) (ht : t∈Icc (0:ℝ) u) : -t∈Icc (-u) u :=
    ⟨neg_le_neg ht.2,by linarith only [ht.1,u0]⟩
  have negInt (t : ℝ) (ht : t∈Ioo (0:ℝ) u) : -t∈Ioo (-u) u :=
    ⟨neg_lt_neg ht.2,by linarith only [ht.1,u0]⟩
  have negR (t : ℝ) : HasDerivAt (fun t:ℝ=> -t) (-1) t := (hasDerivAt_id' t).neg
  have a' (t:ℝ) (ht : t∈Ioo (0:ℝ) u) : HasDerivAt F (D t) t := by
    have w : HasDerivAt (f ∘ (fun t:ℝ=> -t)) (d (-t)*(-1)) t :=
      HasDerivAt.comp t (a (-t) (negInt t ht)) (negR t)
    change HasDerivAt F (d (-t)*(-1)) t at w
    rw [mul_neg_one] at w
    exact w
  have b' (t:ℝ) (ht : t∈Ioo (0:ℝ) u) : HasDerivAt D (E t) t := by
    have w : HasDerivAt (d ∘ (fun t:ℝ=> -t)) (dd (-t)*(-1)) t :=
      HasDerivAt.comp t (b (-t) (negInt t ht)) (negR t)
    have z : HasDerivAt D (-(dd (-t)*(-1))) t := HasDerivAt.neg w
    rw [mul_neg_one,neg_neg] at z
    exact z
  have minus := norm_lapse_one_true_Taylor F D E u M u0.le hM.le
    (hf.comp continuous_neg.continuousOn negMap)
    ((hd.comp continuous_neg.continuousOn negMap).neg)
    (hdd.comp continuous_neg.continuousOn negMap) a' b' (fun t ht=>P (-t) (negMap t ht))
  have usq : M*u^2/2=f 0 := by
    dsimp [u]
    rw [Real.sq_sqrt (by positivity : 0≤2*f 0/M)]
    field_simp [hM.ne']
  have ep : 0≤f 0+u*d 0+M*u^2/2 := by
    have h := (abs_le.mp plus).2
    linarith only [h,fp]
  have em : 0≤f 0-u*d 0+M*u^2/2 := by
    have h := (abs_le.mp minus).2
    simp only [F,D,neg_zero,mul_neg] at h
    linarith only [h,fm]
  exact killingTail_positive_norm_gradient hf0 hM ep em

end
end EMClassification
#print axioms EMClassification.norm_lapse_one_true_Taylor
#print axioms EMClassification.norm_same_positive_lapse_sqrt_gradient

