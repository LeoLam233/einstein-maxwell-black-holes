import TOD4_TOD5_S1_ACTUAL_COMPACT_TWO_LABEL_CARRIER_NATIVE_LIFT_DIAMETER_CONTROL_R2
import TOD2_REALIZATION_ACTUAL_COMPACT_CLOCKED_CAUSAL_WORD_LIMIT_R6

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A common compact carrier with genuine separated labels turns
an equicontinuity modulus of the projected paths into a common
modulus of their continuous lifts. The intermediate connected
pieces remain in a single small label room, even over a two-label
physical event. -/
theorem actualS1_compact_two_label_carrier_projected_modulus_pays_same_lifted_modulus
    {X Y J : Type*} [MetricSpace X] [MetricSpace Y]
    (K : Set X) (Kc : IsCompact K) (π : X→Y) (πc : ContinuousOn π K)
    (fiber : ∀ y∈π '' K,∃ a b : X,∀ x∈K,π x=y→x=a∨x=b)
    (a b : ℝ) (u : J→ℝ→X)
    (inK : ∀ j,MapsTo (u j) (Icc a b) K)
    (U : ∀ j,ContinuousOn (u j) (Icc a b))
    (proj : ∀ ε>0,∃ δ>0,∀ j s t,s∈Icc a b→t∈Icc a b→dist s t<δ→
      dist (π (u j s)) (π (u j t))<ε) :
    ∀ ε>0,∃ δ>0,∀ j s t,s∈Icc a b→t∈Icc a b→dist s t<δ→dist (u j s) (u j t)<ε := by
  classical
  intro ε ε0
  let Z := π '' K
  have Zc : IsCompact Z := Kc.image_of_continuousOn πc
  have loc (y : Z) : ∃ O : Set Y,IsOpen O ∧ y.val∈O ∧
      ∀ T : Set X,T⊆K→IsPreconnected T→MapsTo π T O→
        ∀ x∈T,∀ z∈T,dist x z<ε := by
    obtain ⟨c,d,h⟩ := fiber y.val y.property
    exact actualS1_compact_two_label_carrier_has_local_connected_lift_diameter_control
      K Kc π πc y.val c d h ε ε0
  choose O Oo OY S using loc
  have cover : Z⊆⋃ y : Z,O y := fun y Y=>mem_iUnion.mpr ⟨⟨y,Y⟩,OY ⟨y,Y⟩⟩
  obtain ⟨r,r0,Q⟩ := lebesgue_number_lemma_of_metric Zc Oo cover
  obtain ⟨δ,δ0,P⟩ := proj r r0
  refine ⟨δ,δ0,fun j s t ss tt st=>?_⟩
  let m := min s t
  let n := max s t
  let L := Icc m n
  have mI : m∈Icc a b := ⟨le_min ss.1 tt.1,(min_le_left _ _).trans ss.2⟩
  have LX : L⊆Icc a b := fun p pL=>
    ⟨mI.1.trans pL.1,pL.2.trans (max_le ss.2 tt.2)⟩
  have sm : s∈L := ⟨min_le_left _ _,le_max_left _ _⟩
  have tn : t∈L := ⟨min_le_right _ _,le_max_right _ _⟩
  have mid (p : ℝ) (pL : p∈L) : dist p m≤dist s t := by
    rw [Real.dist_eq p m,abs_of_nonneg (sub_nonneg.mpr pL.1),Real.dist_eq]
    rcases le_total s t with h|h
    · have p' : p≤t := pL.2.trans_eq (max_eq_right h)
      rw [show m=s from min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [p']
    · have p' : p≤s := pL.2.trans_eq (max_eq_left h)
      rw [show m=t from min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [p']
  have Kmid : π (u j m)∈Z := ⟨u j m,inK j mI,rfl⟩
  obtain ⟨y,Y⟩ := Q _ Kmid
  let T := u j '' L
  have TK : T⊆K := by rintro p ⟨q,Q,rfl⟩; exact inK j (LX Q)
  have Tp : IsPreconnected T := isPreconnected_Icc.image _ ((U j).mono LX)
  have TM : MapsTo π T (O y) := by
    rintro p ⟨q,Q,rfl⟩
    apply Y
    exact P j q m (LX Q) mI ((mid q Q).trans_lt st)
  exact S y T TK Tp TM (u j s) ⟨s,sm,rfl⟩ (u j t) ⟨t,tn,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_compact_two_label_carrier_projected_modulus_pays_same_lifted_modulus
