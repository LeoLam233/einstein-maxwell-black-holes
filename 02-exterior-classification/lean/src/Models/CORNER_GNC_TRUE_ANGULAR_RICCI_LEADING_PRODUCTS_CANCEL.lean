import TOD2_CORNER_GNC_ACTUAL_RICCI_TIME_VARIATION_R2
import TOD2_CORNER_GNC_ACTUAL_SCREEN_CONNECTION_TOP_ROWS_R2

/-! C30R L2113–L2118. Cancellation of the only exceptional
order-(m−1) Christoffel product terms in the actual angular Ricci
variation. The ∑Γ trace cancellation is kept as a sum, never
incorrectly imposed term by term. -/
namespace EMClassification.WedgeEdge
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncScreenSlot (i:GIx) : Prop := i=2∨i=3

def gncPossibleExceptionalVariation (a i j:GIx) : Prop :=
  (a=0 ∧ gncScreenSlot i ∧ gncScreenSlot j) ∨
  (gncScreenSlot a ∧ ((i=1∧gncScreenSlot j)∨(gncScreenSlot i∧j=1)))

private theorem gnc_screen_not_time (i:GIx) (h:gncScreenSlot i) : i≠0 := by
  rcases h with rfl|rfl <;> decide

private theorem gnc_screen_not_radial (i:GIx) (h:gncScreenSlot i) : i≠1 := by
  rcases h with rfl|rfl <;> decide

theorem gnc_actual_angular_Ricci_exceptional_product_cancellation
    (G P:GIx→GIx→GIx→ℝ) (a b:GIx) (ha:gncScreenSlot a) (hb:gncScreenSlot b)
    (support:∀ i j k,¬gncPossibleExceptionalVariation i j k→P i j k=0)
    (radial:∀ i j,gncScreenSlot i→gncScreenSlot j→G 1 i j=0)
    (mixed:∀ i j,gncScreenSlot i→gncScreenSlot j→G i j 0=0)
    (trace:(∑ k:GIx,G k k 0)=0) :
    (∑ k:GIx, ∑ l:GIx,
       (P k k l*G l a b+G k k l*P l a b-
         (P k b l*G l a k+G k b l*P l a k)))=0 := by
  have a1 := gnc_screen_not_radial a ha
  have b1 := gnc_screen_not_radial b hb
  have f1 (k l:GIx) : P k k l*G l a b=0 := by
    by_cases K:gncPossibleExceptionalVariation k k l
    · have E : l=1 := by
        rcases K with ⟨e,h,_⟩|⟨h,V⟩
        · exact (gnc_screen_not_time k h e).elim
        · rcases V with ⟨e,_⟩|⟨_,e⟩
          · exact (gnc_screen_not_radial k h e).elim
          · exact e
      rw [E,radial a b ha hb,mul_zero]
    · rw [support k k l K,zero_mul]
  have f2 (l:GIx) : (∑ k:GIx,G k k l)*P l a b=0 := by
    by_cases K:gncPossibleExceptionalVariation l a b
    · have E : l=0 := by
        rcases K with ⟨e,_,_⟩|⟨_,V⟩
        · exact e
        · rcases V with ⟨e,_⟩|⟨_,e⟩
          · exact (a1 e).elim
          · exact (b1 e).elim
      rw [E,trace,zero_mul]
    · rw [support l a b K,mul_zero]
  have f3 (k l:GIx) : P k b l*G l a k=0 := by
    by_cases K:gncPossibleExceptionalVariation k b l
    · rcases K with ⟨e,_,hl⟩|⟨hk,V⟩
      · rw [e,mixed l a hl ha,mul_zero]
      · rcases V with ⟨e,_⟩|⟨_,e⟩
        · exact (b1 e).elim
        · rw [e,radial a k ha hk,mul_zero]
    · rw [support k b l K,zero_mul]
  have f4 (k l:GIx) : G k b l*P l a k=0 := by
    by_cases K:gncPossibleExceptionalVariation l a k
    · rcases K with ⟨e,_,hk⟩|⟨hl,V⟩
      · rw [e,mixed k b hk hb,zero_mul]
      · rcases V with ⟨e,_⟩|⟨_,e⟩
        · exact (a1 e).elim
        · rw [e,radial b l hb hl,zero_mul]
    · rw [support l a k K,mul_zero]
  simp only [f1,f3,f4,zero_add,sub_zero]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,f2,Finset.sum_const_zero]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_angular_Ricci_exceptional_product_cancellation
