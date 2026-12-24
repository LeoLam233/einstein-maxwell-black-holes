import TOD2_CORNER_GNC_TRUE_ANGULAR_RICCI_LEADING_PRODUCTS_CANCEL
import TOD2_CORNER_GNC_ACTUAL_TAYLOR_PRODUCT_ORDER

/-! Push the finite exceptional angular Ricci product cancellation
through the genuine one-variable radial Taylor functional, rather
than assuming independent coefficient algebra for the physical jet. -/
namespace EMClassification.WedgeEdge
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem gnc_taylor_linear_add (n:ℕ) (f g:ℝ→ℝ)
    (F:ContDiffAt ℝ n f 0) (G:ContDiffAt ℝ n g 0) :
    gncActualTaylorReal n (f+g)=gncActualTaylorReal n f+gncActualTaylorReal n g := by
  unfold gncActualTaylorReal
  rw [iteratedDeriv_add F G,add_div]

private theorem gnc_taylor_linear_sub (n:ℕ) (f g:ℝ→ℝ)
    (F:ContDiffAt ℝ n f 0) (G:ContDiffAt ℝ n g 0) :
    gncActualTaylorReal n (f-g)=gncActualTaylorReal n f-gncActualTaylorReal n g := by
  unfold gncActualTaylorReal
  rw [iteratedDeriv_sub F G,sub_div]

private theorem gnc_taylor_linear_sum
    {I:Type*} (n:ℕ) (s:Finset I) (f:I→ℝ→ℝ)
    (F:∀ i∈s,ContDiffAt ℝ n (f i) 0) :
    gncActualTaylorReal n (∑ i∈s,f i)=∑ i∈s,gncActualTaylorReal n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gncActualTaylorReal]
  | @insert i s h ih =>
    have FS (j:I) (hj:j∈s) := F j (Finset.mem_insert_of_mem hj)
    have FI := F i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert h]
    have D : ContDiffAt ℝ n (∑ j∈s,f j) 0 := by
      convert ContDiffAt.sum FS using 1
      funext x
      simp only [Finset.sum_apply]
    rw [gnc_taylor_linear_add n (f i) (∑ j∈s,f j) FI D,ih FS]

private theorem gnc_taylor_first_mixed_order
    (n:ℕ) (P G:ℝ→ℝ) (ps:ContDiffAt ℝ n P 0) (gs:ContDiffAt ℝ n G 0)
    (low:∀ j<n,iteratedDeriv j P 0=0) :
    gncActualTaylorReal n (P*G)=gncActualTaylorReal n P*G 0 := by
  have L : ∀ j<0,iteratedDeriv j G 0=0 :=
    fun _ hj=>(Nat.not_lt_zero _ hj).elim
  have T := gnc_actual_product_at_first_paid_Taylor_order P G n 0
    (by simpa only [Nat.add_zero] using ps)
    (by simpa only [Nat.add_zero] using gs) low L
  simpa only [Nat.add_zero,show gncActualTaylorReal 0 G=G 0 by simp [gncActualTaylorReal]] using T

theorem gnc_true_angular_Ricci_Taylor_products_vanish
    (n:ℕ) (G P:GIx→GIx→GIx→ℝ→ℝ) (a b:GIx) (ha:gncScreenSlot a) (hb:gncScreenSlot b)
    (GD:∀ i j k,ContDiffAt ℝ n (G i j k) 0)
    (PD:∀ i j k,ContDiffAt ℝ n (P i j k) 0)
    (lower:∀ i j k,∀ s<n,iteratedDeriv s (P i j k) 0=0)
    (support:∀ i j k,¬gncPossibleExceptionalVariation i j k→gncActualTaylorReal n (P i j k)=0)
    (radial:∀ i j,gncScreenSlot i→gncScreenSlot j→G 1 i j 0=0)
    (mixed:∀ i j,gncScreenSlot i→gncScreenSlot j→G i j 0 0=0)
    (trace:(∑ k:GIx,G k k 0 0)=0) :
    gncActualTaylorReal n (fun r=>∑ k:GIx,∑ l:GIx,
      (P k k l r*G l a b r+G k k l r*P l a b r-
        (P k b l r*G l a k r+G k b l r*P l a k r)))=0 := by
  let F := fun (k l:GIx)=>P k k l*G l a b+G k k l*P l a b-
    (P k b l*G l a k+G k b l*P l a k)
  have FD (k l:GIx) : ContDiffAt ℝ n (F k l) 0 :=
    (((PD k k l).mul (GD l a b)).add ((GD k k l).mul (PD l a b))).sub
      (((PD k b l).mul (GD l a k)).add ((GD k b l).mul (PD l a k)))
  have T (i j k p q r:GIx) :
      gncActualTaylorReal n (P i j k*G p q r)=gncActualTaylorReal n (P i j k)*G p q r 0 :=
    gnc_taylor_first_mixed_order n _ _ (PD _ _ _) (GD _ _ _) (lower _ _ _)
  have U (i j k p q r:GIx) :
      gncActualTaylorReal n (G p q r*P i j k)=G p q r 0*gncActualTaylorReal n (P i j k) := by
    rw [mul_comm (G p q r),T,mul_comm]
  have TF (k l:GIx) : gncActualTaylorReal n (F k l)=
      gncActualTaylorReal n (P k k l)*G l a b 0+G k k l 0*gncActualTaylorReal n (P l a b)-
      (gncActualTaylorReal n (P k b l)*G l a k 0+G k b l 0*gncActualTaylorReal n (P l a k)) := by
    unfold F
    rw [gnc_taylor_linear_sub n (P k k l*G l a b+G k k l*P l a b)
      (P k b l*G l a k+G k b l*P l a k)
      (((PD k k l).mul (GD l a b)).add ((GD k k l).mul (PD l a b)))
      (((PD k b l).mul (GD l a k)).add ((GD k b l).mul (PD l a k))),
      gnc_taylor_linear_add n (P k k l*G l a b) (G k k l*P l a b)
        ((PD k k l).mul (GD l a b)) ((GD k k l).mul (PD l a b)),
      gnc_taylor_linear_add n (P k b l*G l a k) (G k b l*P l a k)
        ((PD k b l).mul (GD l a k)) ((GD k b l).mul (PD l a k)),
      T,U,T,U]
  have E : (fun r=>∑ k:GIx,∑ l:GIx,
      (P k k l r*G l a b r+G k k l r*P l a b r-
        (P k b l r*G l a k r+G k b l r*P l a k r)))=
      (∑ k:GIx,∑ l:GIx,F k l) := by
    funext r
    simp only [F,Finset.sum_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  have Fs (k:GIx) : ContDiffAt ℝ n (∑ l:GIx,F k l) 0 := by
    convert ContDiffAt.sum (s:=Finset.univ) (fun l _=>FD k l) using 1
    funext x
    simp only [Finset.sum_apply,F]
  rw [E,gnc_taylor_linear_sum n Finset.univ (fun k:GIx=>∑ l:GIx,F k l) (fun k _=>Fs k)]
  have Tf (k:GIx) : gncActualTaylorReal n (∑ l:GIx,F k l)=
      ∑ l:GIx,gncActualTaylorReal n (F k l) :=
    gnc_taylor_linear_sum n Finset.univ (F k) (fun l _=>FD k l)
  simp only [Tf,TF]
  exact gnc_actual_angular_Ricci_exceptional_product_cancellation
    (fun i j k=>G i j k 0) (fun i j k=>gncActualTaylorReal n (P i j k)) a b ha hb
      support radial mixed trace

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_true_angular_Ricci_Taylor_products_vanish
