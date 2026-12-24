import TOD4_TOD5_S1_ACTUAL_COMPACT_TWO_LABEL_LIFTS_KEEP_UNIFORM_ARC_MODULUS_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Even before a widened arc returns to the original labelled
carrier, a source neighborhood of the same compact carrier
blocks jumps over its two true labels. This neither lifts
arbitrary ambient curves nor assumes the widened arc lies in K. -/
theorem actualS1_two_label_compact_limit_controls_nearby_thickened_connected_images
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (K : Set X) (Kc : IsCompact K) (π : X→Y) (πc : Continuous π)
    (y : Y) (a b : X) (fiber : ∀ x∈K,π x=y→x=a∨x=b)
    (ε : ℝ) (e0 : 0<ε) :
    ∃ (O : Set Y) (V : Set X),IsOpen O ∧ y∈O ∧ IsOpen V ∧ K⊆V ∧
      ∀ T : Set X,T⊆V→IsPreconnected T→MapsTo π T O→
        ∀ x∈T,∀ z∈T,dist x z<ε := by
  classical
  have room (B : Set X) (Bo : IsOpen B) (Fb : ∀ x∈K,π x=y→x∈B) :
      ∃ O : Set Y,∃ V : Set X,IsOpen O ∧ y∈O ∧ IsOpen V ∧ K⊆V ∧
        ∀ x∈V,π x∈O→x∈B := by
    let W := π '' (K\B)
    have C : IsClosed W := ((Kc.inter_right Bo.isClosed_compl).image πc).isClosed
    have Yn : y∉W := by rintro ⟨x,X,Y⟩; exact X.2 (Fb x X.1 Y)
    obtain ⟨ρ,ρ0,P⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (C.isOpen_compl.mem_nhds Yn)
    let V := (π ⁻¹' closedBall y ρ)ᶜ ∪ B
    have Vo : IsOpen V := (isClosed_closedBall.preimage πc).isOpen_compl.union Bo
    have KV : K⊆V := by
      intro x X
      by_cases A : x∈B
      · exact Or.inr A
      · apply Or.inl
        intro Q
        exact P Q ⟨x,⟨X,A⟩,rfl⟩
    refine ⟨ball y ρ,V,isOpen_ball,mem_ball_self ρ0,Vo,KV,fun x X Y=>?_⟩
    exact X.elim (fun N=>(N (ball_subset_closedBall Y)).elim) id
  by_cases eq : a=b
  · let B := ball a (ε/3)
    have r0 : 0<ε/3 := by positivity
    obtain ⟨O,V,Oo,Y,Vo,KV,S⟩ := room B isOpen_ball (fun x X Y=>by
      have E : x=a := (fiber x X Y).elim id (fun e=>e.trans eq.symm)
      rw [E]
      exact mem_ball_self r0)
    refine ⟨O,V,Oo,Y,Vo,KV,fun T TV _ M x X z Z=>?_⟩
    have A : dist x a<ε/3 := S x (TV X) (M X)
    have B : dist a z<ε/3 := by rw [dist_comm]; exact S z (TV Z) (M Z)
    linarith only [A,B,dist_triangle x a z,e0]
  · let r := min (ε/3) (dist a b/3)
    have r0 : 0<r := lt_min (by positivity) (div_pos (dist_pos.mpr eq) (by norm_num))
    let A := ball a r
    let B := ball b r
    have AB : Disjoint A B := Set.disjoint_left.mpr (fun x X Y=>by
      have P : dist a x<r := by rw [dist_comm]; exact X
      have Q : dist x b<r := Y
      have G : r≤dist a b/3 := min_le_right _ _
      linarith only [dist_triangle a x b,P,Q,G,dist_nonneg (x:=a) (y:=b)])
    obtain ⟨O,V,Oo,Y,Vo,KV,S⟩ := room (A∪B) (isOpen_ball.union isOpen_ball) (fun x X Y=>by
      rcases fiber x X Y with e|e
      · exact Or.inl (e.symm ▸ mem_ball_self r0)
      · exact Or.inr (e.symm ▸ mem_ball_self r0))
    refine ⟨O,V,Oo,Y,Vo,KV,fun T TV pconn M x X₀ z Z=>?_⟩
    have TT : T⊆A∪B := fun x X=>S x (TV X) (M X)
    have rε : r≤ε/3 := min_le_left _ _
    have same (c : X) (P : x∈ball c r) (J : z∈ball c r) : dist x z<ε := by
      have J' : dist c z<r := by rw [dist_comm]; exact J
      have P' : dist x c<r := P
      linarith only [dist_triangle x c z,P',J',rε,e0]
    have empty (TA : (T∩A).Nonempty) (TB : (T∩B).Nonempty) : False := by
      obtain ⟨w,W,AW,BW⟩ := pconn A B isOpen_ball isOpen_ball TT TA TB
      exact Set.disjoint_left.mp AB AW BW
    rcases TT X₀ with aX|bX <;> rcases TT Z with aZ|bZ
    · exact same a aX aZ
    · exact (empty ⟨x,X₀,aX⟩ ⟨z,Z,bZ⟩).elim
    · exact (empty ⟨z,Z,aZ⟩ ⟨x,X₀,bX⟩).elim
    · exact same b bX bZ

/-- Compactness for actual arcs of the thickening, which can leave
the original closed side. The shrinking neighborhoods are in the
separated source itself. Their projected equicontinuity now pays
the source equicontinuity without an assumed actual-D lift of each
widened arc. -/
theorem actualS1_shrinking_thickened_arc_family_keeps_uniform_modulus_in_the_same_separated_source
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (K : Set X) (Kc : IsCompact K) (π : X→Y) (πc : Continuous π)
    (fiber : ∀ y∈π '' K,∃ a b : X,∀ x∈K,π x=y→x=a∨x=b)
    (a b : ℝ) (u : ℕ→ℝ→X)
    (shrink : ∀ V : Set X,IsOpen V→K⊆V→∀ᶠ n in atTop,MapsTo (u n) (Icc a b) V)
    (U : ∀ j,ContinuousOn (u j) (Icc a b))
    (proj : ∀ ε>0,∃ δ>0,∀ j s t,s∈Icc a b→t∈Icc a b→dist s t<δ→
      dist (π (u j s)) (π (u j t))<ε) :
    ∀ ε>0,∃ δ>0,∀ᶠ n in atTop,∀ s t,s∈Icc a b→t∈Icc a b→dist s t<δ→
      dist (u n s) (u n t)<ε := by
  classical
  intro ε ε0
  let Z := π '' K
  have Zc : IsCompact Z := Kc.image πc
  have loc (y : Z) : ∃ (O : Set Y) (V : Set X),IsOpen O ∧ y.val∈O ∧ IsOpen V ∧ K⊆V ∧
      ∀ T : Set X,T⊆V→IsPreconnected T→MapsTo π T O→
        ∀ x∈T,∀ z∈T,dist x z<ε := by
    obtain ⟨c,d,F⟩ := fiber y.val y.property
    exact actualS1_two_label_compact_limit_controls_nearby_thickened_connected_images
      K Kc π πc y.val c d F ε ε0
  choose O V Oo OY Vo KV S using loc
  have cover : Z⊆⋃ y : Z,O y := fun y Y=>mem_iUnion.mpr ⟨⟨y,Y⟩,OY ⟨y,Y⟩⟩
  obtain ⟨Q,cQ⟩ := Zc.elim_finite_subcover O Oo cover
  let I := {i : Z // i∈Q}
  have cov : Z⊆⋃ i : I,O i.val := by
    intro y Y
    obtain ⟨i,A⟩ := mem_iUnion.mp (cQ Y)
    obtain ⟨iQ,Yi⟩ := mem_iUnion.mp A
    exact mem_iUnion.mpr ⟨⟨i,iQ⟩,Yi⟩
  obtain ⟨r,r0,L⟩ := lebesgue_number_lemma_of_metric Zc (fun i : I=>Oo i.val) cov
  obtain ⟨δ,δ0,P⟩ := proj (r/2) (half_pos r0)
  let W := ⋃ y : Z,ball y.val (r/2)
  have Wo : IsOpen W := isOpen_iUnion (fun _=>isOpen_ball)
  have KW : K⊆π ⁻¹' W := fun x X=>mem_iUnion.mpr ⟨⟨π x,⟨x,X,rfl⟩⟩,mem_ball_self (half_pos r0)⟩
  have main : ∀ᶠ n in atTop,∀ i : I,MapsTo (u n) (Icc a b) (V i.val) :=
    Filter.eventually_all.mpr (fun i=>shrink (V i.val) (Vo i.val) (KV i.val))
  refine ⟨δ,δ0,?_⟩
  filter_upwards [main,shrink _ (Wo.preimage πc) KW] with n nV nW
  intro s t ss tt st
  let m := min s t
  let q := max s t
  let J := Icc m q
  have mI : m∈Icc a b := ⟨le_min ss.1 tt.1,(min_le_left _ _).trans ss.2⟩
  have JI : J⊆Icc a b := fun p pJ=>
    ⟨mI.1.trans pJ.1,pJ.2.trans (max_le ss.2 tt.2)⟩
  have sm : s∈J := ⟨min_le_left _ _,le_max_left _ _⟩
  have tq : t∈J := ⟨min_le_right _ _,le_max_right _ _⟩
  have mid (p : ℝ) (pJ : p∈J) : dist p m≤dist s t := by
    rw [Real.dist_eq p m,abs_of_nonneg (sub_nonneg.mpr pJ.1),Real.dist_eq]
    rcases le_total s t with h|h
    · have p' : p≤t := pJ.2.trans_eq (max_eq_right h)
      rw [show m=s from min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [p']
    · have p' : p≤s := pJ.2.trans_eq (max_eq_left h)
      rw [show m=t from min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [p']
  obtain ⟨y,Y⟩ := mem_iUnion.mp (nW mI)
  obtain ⟨i,I'⟩ := L y.val y.property
  let T := u n '' J
  have TV : T⊆V i.val := by rintro v ⟨t,T,rfl⟩; exact nV i (JI T)
  have Tc : IsPreconnected T := isPreconnected_Icc.image _ ((U n).mono JI)
  have Tπ : MapsTo π T (O i.val) := by
    rintro v ⟨t,T,rfl⟩
    apply I'
    have P' := P n t m (JI T) mI ((mid t T).trans_lt st)
    exact (dist_triangle (π (u n t)) (π (u n m)) y.val).trans_lt
      ((add_lt_add P' Y).trans_eq (by ring))
  exact S i.val T TV Tc Tπ (u n s) ⟨s,sm,rfl⟩ (u n t) ⟨t,tq,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_label_compact_limit_controls_nearby_thickened_connected_images
#print axioms EMClassification.Tod4.actualS1_shrinking_thickened_arc_family_keeps_uniform_modulus_in_the_same_separated_source
