import C30RTod6EveryCompactSetOfGenuineMovingAngularCentresSharesOneSpacetimeRindlerRectangleAndOnePositivePhysicalScaleInTheActualOrdinaryAndBothMixedOriginalWriters
namespace EMClassification.C30RSeatEnds
open Set Metric TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ω"=>(ℝ×ℝ)

/-- A genuine finite open chart book can be shrunk to finitely many compact *receiving-coordinate* feet. Local estimates on these compact feet are uniform on the whole physical angular carrier. The cutoff is chosen after ε and may depend on it; the statement also keeps one original chart for both the test and the observations. -/
theorem c30rTod6_a_finite_original_angular_book_with_eventually_uniform_cuts_on_its_compact_true_feet_has_one_common_physical_scale_and_one_late_cut_for_every_original_angle
 {C:Type*}[TopologicalSpace C][CompactSpace C]
 (I₀:Finset C)(θ:C→OpenPartialHomeomorph C Ω)(V:C→Set C)
 (vo:∀j,IsOpen (V j))(src:∀j,V j⊆(θ j).source)(cover:∀x,∃j∈I₀,x∈V j)
 (ok:C→Set Ω→ℝ→ℕ→Prop)
 (localCut:∀j∈I₀,∀D:Set Ω,IsCompact D→(∀y∈D,∃x∈V j,θ j x=y)→
   ∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N:ℕ,∀n≥N,ok j D ε n):
 ∃L:Finset C,∃pick:C→C,∃U:C→Opens C,∃D:C→Set Ω,
 (∀p,pick p∈I₀ ∧ p∈U p ∧ IsCompact (D p) ∧ (∀x∈U p,x∈V (pick p) ∧ θ (pick p) x∈D p) ∧
     ∀y∈D p,∃x∈V (pick p),θ (pick p) x=y) ∧
 (∀x,∃p∈L,x∈U p) ∧
 ∃δ>0,∀ε∈Ioc (0:ℝ) δ,∃N:ℕ,∀n≥N,∀p∈L,ok (pick p) (D p) ε n:=by
 classical
 have point(p:C):∃j:C,∃U:Opens C,∃D:Set Ω,
    j∈I₀ ∧ p∈U ∧ IsCompact D ∧ (∀x∈U,x∈V j ∧ θ j x∈D) ∧ ∀y∈D,∃x∈V j,θ j x=y:=by
   obtain ⟨j,hj,pj⟩:=cover p
   let k:=θ j
   let W:Set Ω:=k.target∩k.symm ⁻¹' V j
   have openW:IsOpen W:=k.continuousOn_symm.isOpen_inter_preimage k.open_target (vo j)
   have pIn:k p∈W:=⟨k.map_source (src j pj),by change k.symm (k p)∈V j;rw [k.left_inv (src j pj)];exact pj⟩
   obtain ⟨r,rp,br⟩:=Metric.mem_nhds_iff.mp (openW.mem_nhds pIn)
   let D:=closedBall (k p) (r/2)
   have dw:D⊆W:=(closedBall_subset_ball (half_lt_self rp)).trans br
   let U:Opens C:=⟨V j∩k ⁻¹' ball (k p) (r/2),
        (k.continuousOn.mono (src j)).isOpen_inter_preimage (vo j) isOpen_ball⟩
   refine ⟨j,U,D,hj,⟨pj,Metric.mem_ball_self (half_pos rp)⟩,isCompact_closedBall _ _,?_,?_⟩
   · intro x hx;exact ⟨hx.1,ball_subset_closedBall hx.2⟩
   · intro y hy;exact ⟨k.symm y,(dw hy).2,k.right_inv (dw hy).1⟩
 choose pick U D hp using point
 obtain ⟨L,hL⟩:=isCompact_univ.elim_finite_subcover (fun p=>(U p:Set C)) (fun p=>(U p).isOpen)
   (fun x _=>mem_iUnion.mpr ⟨x,(hp x).2.1⟩)
 have one(p:C):∃d>0,∀ε∈Ioc (0:ℝ) d,∃N:ℕ,∀n≥N,ok (pick p) (D p) ε n:=
   localCut _ (hp p).1 _ (hp p).2.2.1 (hp p).2.2.2.2
 choose d dd after using one
 have common(J:Finset C):∃v>0,∀p∈J,v≤d p:=by
   induction J using Finset.induction_on with
   | empty=>exact ⟨1,zero_lt_one,by simp⟩
   | @insert j J _ ih=>
     obtain ⟨v,vp,less⟩:=ih
     refine ⟨min v (d j),lt_min vp (dd j),?_⟩
     intro p hp;rcases Finset.mem_insert.mp hp with rfl|h
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (less _ h)
 obtain ⟨δ,dp,less⟩:=common L
 refine ⟨L,pick,U,D,hp,?_,δ,dp,?_⟩
 · intro x;obtain ⟨p,hp,hx⟩:=mem_iUnion₂.mp (hL (mem_univ x));exact ⟨p,hp,hx⟩
 · intro ε he
   have jointly(J:Finset C)(hJ:J⊆L):∃N:ℕ,∀n≥N,∀p∈J,ok (pick p) (D p) ε n:=by
     induction J using Finset.induction_on with
     | empty=>exact ⟨0,by simp⟩
     | @insert j J _ ih=>
       obtain ⟨N₀,a⟩:=ih (fun p hp=>hJ (Finset.mem_insert_of_mem hp))
       obtain ⟨N₁,b⟩:=after j ε ⟨he.1,he.2.trans (less j (hJ (Finset.mem_insert_self _ _)))⟩
       refine ⟨max N₀ N₁,?_⟩
       intro n hn p hp;rcases Finset.mem_insert.mp hp with rfl|h
       · exact b n ((le_max_right _ _).trans hn)
       · exact a n ((le_max_left _ _).trans hn) p h
   exact jointly L (fun _ h=>h)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_finite_original_angular_book_with_eventually_uniform_cuts_on_its_compact_true_feet_has_one_common_physical_scale_and_one_late_cut_for_every_original_angle
