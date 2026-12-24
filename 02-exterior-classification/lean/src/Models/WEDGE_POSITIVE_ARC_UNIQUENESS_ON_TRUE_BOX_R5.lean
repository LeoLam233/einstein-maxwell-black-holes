import TOD2_WEDGE_ACTUAL_ANCHORED_VOL_TAIL_UNIQUE_R8

/-! Uniqueness is applied only along the actual inward-to-
endpoint segment. Constructing a negative-time physical
graph beyond the lip is unnecessary: clamp the difference
to zero for negative time before using the fixed-box norm. -/
namespace EMClassification
open Set Filter Function GeodesicPath MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 4830
set_option maxHeartbeats 4600000

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem norm_actual_wedge_positive_arc_uses_same_fixed_box_unique
    (T K:ℝ) (t0:0≤T) (k0:0≤K) (small:T*K<1)
    (F:V→V) (Fc:Continuous F) (u v:C(TimeBox T,V)) (q:V)
    (initial:∀t:TimeBox T,t.val=0→u t=q ∧ v t=q)
    (ue:∀t:TimeBox T,0≤t.val→u t=q+pathPrimitiveCLM T t0 (pathPostcompose F Fc u) t)
    (ve:∀t:TimeBox T,0≤t.val→v t=q+pathPrimitiveCLM T t0 (pathPostcompose F Fc v) t)
    (price:∀t:TimeBox T,0≤t.val→‖F (u t)-F (v t)‖≤K*‖u t-v t‖) :
    ∀t:TimeBox T,0≤t.val→u t=v t := by
  let z : TimeBox T := ⟨0,neg_nonpos.mpr t0,t0⟩
  let P : C(TimeBox T,TimeBox T) :=
    ⟨fun t=>⟨max 0 t.val,(neg_nonpos.mpr t0).trans (le_max_left _ _),max_le t0 t.property.2⟩,
      ((continuous_const.max continuous_subtype_val).subtype_mk _)⟩
  have p₁ (t:TimeBox T) : 0≤(P t).val := le_max_left _ _
  have pᵢ (t:TimeBox T) (h:0≤t.val) : P t=t := Subtype.ext (max_eq_right h)
  have pz (t:TimeBox T) (h:t.val≤0) : P t=z := Subtype.ext (max_eq_left h)
  let a := u.comp P
  let b := v.comp P
  let c := pathPostcompose F Fc a-pathPostcompose F Fc b
  let o := pathPostcompose F Fc u-pathPostcompose F Fc v
  have zero (t:TimeBox T) (h:t.val≤0) : a t=b t ∧ c t=0 := by
    change u (P t)=v (P t) ∧ F (u (P t))-F (v (P t))=0
    rw [pz t h,(initial z rfl).1,(initial z rfl).2,sub_self]
    trivial
  have I : a-b=pathPrimitiveCLM T t0 c := by
    ext t
    change a t-b t=(∫s in (0:ℝ)..t.val,clampPath T t0 c s)
    by_cases ht:0≤t.val
    · have U : a t=u t := congrArg u (pᵢ t ht)
      have V : b t=v t := congrArg v (pᵢ t ht)
      have eof : u t-v t=pathPrimitiveCLM T t0 o t := by
        unfold o
        rw [map_sub]
        change u t-v t=(pathPrimitiveCLM T t0 (pathPostcompose F Fc u)) t-
          (pathPrimitiveCLM T t0 (pathPostcompose F Fc v)) t
        rw [ue t ht,ve t ht]
        abel
      rw [U,V,eof]
      apply intervalIntegral.integral_congr
      intro s hs
      have X : 0≤s ∧ s≤t.val := by rw [uIcc_of_le ht] at hs; exact hs
      have Y : clampTime T t0 s=⟨s,(neg_nonpos.mpr t0).trans X.1,X.2.trans t.property.2⟩ :=
        clampTime_eq_of_mem T t0 (⟨s,(neg_nonpos.mpr t0).trans X.1,X.2.trans t.property.2⟩:TimeBox T)
      have r : 0≤(clampTime T t0 s).val := by rw [Y];exact X.1
      unfold clampPath
      change F (u (clampTime T t0 s))-F (v (clampTime T t0 s))=
        F (u (P (clampTime T t0 s)))-F (v (P (clampTime T t0 s)))
      rw [pᵢ _ r]
    · have h := (not_le.mp ht).le
      rw [sub_eq_zero.mpr (zero t h).1]
      symm
      convert (intervalIntegral.integral_zero : (∫s in (0:ℝ)..t.val,(0:V))=0) using 1
      apply intervalIntegral.integral_congr
      intro s hs
      have X : t.val≤s ∧ s≤0 := by rw [uIcc_of_ge h] at hs; exact hs
      have Y : clampTime T t0 s=⟨s,t.property.1.trans X.1,X.2.trans t0⟩ :=
        clampTime_eq_of_mem T t0 (⟨s,t.property.1.trans X.1,X.2.trans t0⟩:TimeBox T)
      have r : (clampTime T t0 s).val≤0 := by rw [Y];exact X.2
      exact (zero _ r).2
  have w (t:TimeBox T) : ‖c t‖≤K*‖a t-b t‖ := price (P t) (p₁ t)
  have L := norm_actual_wedge_same_anchored_integral_path_unique T K t0 k0 small a b c I w
  intro t ht
  have w := congrArg (fun c:C(TimeBox T,V)=>c t) L
  change u (P t)=v (P t) at w
  rwa [pᵢ t ht] at w

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_positive_arc_uses_same_fixed_box_unique
