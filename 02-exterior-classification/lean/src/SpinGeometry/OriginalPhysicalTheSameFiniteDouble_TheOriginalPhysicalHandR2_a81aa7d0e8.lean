import C30RSeatSpin.OriginalPhysicalTheOneTrueNormalReflectionNegatesExactlyTheChartHandOfEachCopiedPositiveRoom

/-! Extend the original physical hand over the genuine double. Each
signed seam chart takes the hand read from its connected positive
half. The negative chart is the *literal* reflected old chart. At the
seam, one point in every nearby positive overlap forces the equality
of the two locally constant transition signs. The Maxwell fields and
chosen original coframes are not part of this orientation selection. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

theorem the_same_physical_finite_double_has_its_actual_chart_hands_from_the_one_original_orientation
    (A : ActualSpatialMetricAtlas X) (U : Set X) (ρ : X≃ₜ X)
    (inv : ∀x,ρ (ρ x)=x) (sep : ∀x∈U,ρ x∉U)
    (src : ∀p : U,(A.chart p.val).source⊆U)
    (copy : ∀p : U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (A.chart p.val))
    (m : U→ℝ) (unit : ∀p,m p=1 ∨ m p= -1)
    (old : ∀p q x : U,x.val∈(A.chart p.val).source→x.val∈(A.chart q.val).source→
      m q=m p*actualFiniteCrossingJacobianSign A p.val q.val x.val)
    (sm : ∀p q x,x∈(A.chart p).source→x∈(A.chart q).source→
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (seam : ∀p,p∉U → ρ p∉U →
      ((A.chart p).source∩U).Nonempty ∧ IsPreconnected ((A.chart p).source∩U) ∧ p∈closure U)
    (R : ∀p,p∉U → ρ p∉U → ∀x∈(A.chart p).source,
      ρ x∈(A.chart p).source ∧
      ContDiffAt ℝ ∞ (A.chart p ∘ ρ ∘ (A.chart p).symm) (A.chart p x) ∧
      (actualSpatialJacobian (A.chart p ∘ ρ ∘ (A.chart p).symm) (A.chart p x)).det= -1) :
    ∃ h : X→ℝ,(∀ p,h p=1 ∨ h p= -1) ∧
      (∀p : U,h p.val=m p ∧ h (ρ p.val)= -m p) ∧
      ∀p q x,x∈(A.chart p).source→x∈(A.chart q).source→
        h q=h p*actualFiniteCrossingJacobianSign A p q x := by
  classical
  let Z := {p : X | p∉U ∧ ρ p∉U}
  have hS (p : Z) : ∃ h : ℝ,(h=1 ∨ h= -1) ∧ ∀x q : U,
      x.val∈(A.chart p.val).source → x.val∈(A.chart q.val).source →
      h=m q*actualFiniteCrossingJacobianSign A q.val p.val x.val :=
    the_same_nonempty_connected_positive_part_of_each_crossing_has_one_actual_hand
      A U m unit old sm p.val (seam _ p.property.1 p.property.2).1
      (seam _ p.property.1 p.property.2).2.1
  choose b bu br using hS
  let h (p : X) : ℝ := if hp : p∈U then m ⟨p,hp⟩
    else if rp : ρ p∈U then -m ⟨ρ p,rp⟩ else b ⟨p,hp,rp⟩
  have original (p : U) : h p.val=m p := by
    unfold h
    rw [dif_pos p.property]
  have copied (p : U) : h (ρ p.val)= -m p := by
    unfold h
    rw [dif_neg (sep p.val p.property)]
    have e : ρ (ρ p.val)∈U := (inv p.val).symm ▸ p.property
    have pe : (⟨ρ (ρ p.val),e⟩ : U)=p := Subtype.ext (inv p.val)
    rw [dif_pos e,pe]
  have hZ (p : X) (hp : p∉U) (rp : ρ p∉U) : h p=b ⟨p,hp,rp⟩ := by
    unfold h
    rw [dif_neg hp,dif_neg rp]
  have u (p : X) : h p=1 ∨ h p= -1 := by
    by_cases hp : p∈U
    · rw [original ⟨p,hp⟩]
      exact unit _
    · by_cases rp : ρ p∈U
      · let q : U := ⟨ρ p,rp⟩
        have rq : ρ q.val=p := inv p
        rw [←rq,copied]
        rcases unit q with e | e <;> rw [e] <;> norm_num
      · rw [hZ p hp rp]
        exact bu _
  have srcCopy (p : U) (x : X) :
      x∈(A.chart (ρ p.val)).source ↔ ρ x∈(A.chart p.val).source := by
    rw [copy p,OpenPartialHomeomorph.trans_source]
    change (x∈univ ∧ ρ x∈(A.chart p.val).source)↔_
    simp
  have positive (x : U) (p : X) (xp : x.val∈(A.chart p).source) :
      h p=m x*actualFiniteCrossingJacobianSign A x.val p x.val := by
    by_cases hp : p∈U
    · rw [original ⟨p,hp⟩]
      exact old x ⟨p,hp⟩ x (A.memSource _) xp
    · by_cases rp : ρ p∈U
      · let q : U := ⟨ρ p,rp⟩
        have rq : ρ q.val=p := inv p
        have xx : x.val∈(A.chart (ρ q.val)).source := rq.symm ▸ xp
        exact (sep x.val x.property (src q ((srcCopy q _).mp xx))).elim
      · rw [hZ p hp rp]
        exact br ⟨p,hp,rp⟩ x x xp (A.memSource _)
  have negative (x : U) (p : X) (xp : ρ x.val∈(A.chart p).source) :
      h p=(-m x)*actualFiniteCrossingJacobianSign A (ρ x.val) p (ρ x.val) := by
    by_cases hp : p∈U
    · exact (sep x.val x.property (src ⟨p,hp⟩ xp)).elim
    · by_cases rp : ρ p∈U
      · let q : U := ⟨ρ p,rp⟩
        have rq : ρ q.val=p := inv p
        have xx : ρ x.val∈(A.chart (ρ q.val)).source := rq.symm ▸ xp
        have xq : x.val∈(A.chart q.val).source := by
          have j := (srcCopy q _).mp xx
          rwa [inv] at j
        rw [←rq,copied,the_actual_two_copied_charts_have_exactly_the_old_transition_hand A ρ inv
          (copy x) (copy q),old x q x (A.memSource _) xq]
        ring
      · have xk : x.val∈(A.chart p).source := by
          have a := (R p hp rp _ xp).1
          rwa [inv] at a
        obtain ⟨_,rs,rd⟩ := R p hp rp x.val xk
        have flip := the_actual_one_negative_regular_axis_switch_negates_the_copied_transition_hand
          A ρ inv (copy x) (A.memSource _) xk rs rd
        rw [hZ p hp rp,br ⟨p,hp,rp⟩ x x xk (A.memSource _),flip]
        ring
  have pp (x : U) (p q : X) (xp : x.val∈(A.chart p).source) (xq : x.val∈(A.chart q).source) :
      h q=h p*actualFiniteCrossingJacobianSign A p q x.val := by
    rw [positive x q xq,positive x p xp,
      actual_finite_crossing_jacobian_sign_multiplies_along_three_true_rooms A x.val p q x.val
        (A.memSource _) xp xq,mul_assoc]
  have nn (x : U) (p q : X) (xp : ρ x.val∈(A.chart p).source) (xq : ρ x.val∈(A.chart q).source) :
      h q=h p*actualFiniteCrossingJacobianSign A p q (ρ x.val) := by
    rw [negative x q xq,negative x p xp,
      actual_finite_crossing_jacobian_sign_multiplies_along_three_true_rooms A (ρ x.val) p q (ρ x.val)
        (A.memSource _) xp xq,mul_assoc]
  refine ⟨h,u,fun p=>⟨original p,copied p⟩,?_⟩
  intro p q x xp xq
  by_cases hx : x∈U
  · exact pp ⟨x,hx⟩ p q xp xq
  · by_cases rx : ρ x∈U
    · let y : U := ⟨ρ x,rx⟩
      have e : ρ y.val=x := inv x
      rw [←e] at xp xq ⊢
      exact nn y p q xp xq
    · have loc :=
        actual_finite_crossing_jacobian_sign_is_locally_constant_at_each_true_overlap A p q x xp xq (sm p q x xp xq)
      have safe := ((A.chart p).open_source.inter (A.chart q).open_source).mem_nhds ⟨xp,xq⟩
      have nb := loc.and safe
      obtain ⟨y,⟨d,hy⟩,yu⟩ := mem_closure_iff_nhds.mp (seam x hx rx).2.2 _ nb
      have e := pp ⟨y,yu⟩ p q hy.1 hy.2
      rwa [d] at e

#print axioms the_same_physical_finite_double_has_its_actual_chart_hands_from_the_one_original_orientation
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
