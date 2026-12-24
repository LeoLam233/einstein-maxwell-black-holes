import C30RSeatSpin.OriginalPhysicalTheSameNativeHighVertexSectorReadsItsWholeRadialRoomAndBothTrueRimAlternativesR2
import C30RSeatSpin.OriginalPhysicalAnActualDualSeamIsItsOwnClosedMiddleIntervalAndCanTouchOnlyItsTwoRealDisksR3
import C30RSeatSpin.OriginalPhysicalTwoActualClosedDiskPiecesGlueAlongTheirCommonNativeSeamWithoutDroppingItsOriginalEndpoints

/-! A high primal seam consists of its two native triangle spokes.
Their center is the original edge midpoint. The two endpoints occur
on the true three-quarter cut, not at vertices of a new subdivision.
The same closed interval is used for the high-tree gluing. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}
namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

private theorem three_native_pair_labels_have_three_points [Finite K]
    {a b c : K} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ({a,b,c}:Set K).ncard=3 := by
  rw [Set.ncard_insert_of_notMem (by rintro (h|h); exact ab h; exact ac h),Set.ncard_pair bc]

private theorem native_triangle_retains_the_true_third_vertex_outside_its_own_recorded_edge
    (t : R.NativeClosedTriangle) {a b : K} (ab : a≠b) (inc : ({a,b}:Set K)⊆t.val) :
    ∃c : K,c≠a ∧ c≠b ∧ t.val={a,b,c} := by
  letI : Finite K := R.labelsFinite
  obtain ⟨u,w,z,uw,uz,wz,sh⟩ := t.property.2
  have three : t.val.ncard=3 := sh ▸ three_native_pair_labels_have_three_points uw uz wz
  have out : ∃c∈t.val,c∉({a,b}:Set K) := by
    by_contra! no
    have l := Set.ncard_mono (show t.val⊆({a,b}:Set K) from fun _ h=>no _ h)
    rw [three,Set.ncard_pair ab] at l
    omega
  obtain ⟨c,ct,ce⟩ := out
  have ca : c≠a := fun h=>ce (Or.inl h)
  have cb : c≠b := fun h=>ce (Or.inr h)
  have up : ({a,b,c}:Set K)⊆t.val := by
    rintro k (rfl|rfl|rfl)
    · exact inc (Or.inl rfl)
    · exact inc (Or.inr rfl)
    · exact ct
  exact ⟨c,ca,cb,(Set.eq_of_subset_of_ncard_le up (by
    rw [three,three_native_pair_labels_have_three_points ab ca.symm cb.symm])).symm⟩

private theorem native_pair_of_positive_edge_weights_stays_in_one_of_its_two_actual_closed_triangles
    (e : R.RealUnorientedEdge) {x : X}
    (pa : 0<nativeCutWeight (R:=R) x (D.vertexStart e).val)
    (pb : 0<nativeCutWeight (R:=R) x (D.vertexFinish e).val) :
    x∈R.nativeBarycentricCell (D.faceFirst e).val∨x∈R.nativeBarycentricCell (D.faceSecond e).val := by
  classical
  letI : Finite K := R.labelsFinite
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  let S := R.nativeActualSimplexAt x
  have xS := S.property.2
  have inc : e.val⊆S.val := by
    rw [D.vertexExact]
    rintro i (rfl|rfl)
    · exact R.nativePositiveLabel_is_in_every_true_simplex_carrier xS pa
    · exact R.nativePositiveLabel_is_in_every_true_simplex_carrier xS pb
  by_cases h : S.val⊆e.val
  · exact Or.inl (preimage_mono (convexHull_mono (image_mono
      (h.trans ((D.faceExact e (D.faceFirst e)).2 (Or.inl rfl))))) xS)
  · have out : ∃c∈S.val,c∉e.val := by
      by_contra! no
      exact h (fun j hj=>no j hj)
    obtain ⟨c,cs,ce⟩ := out
    have ca : c≠a := fun p=>ce (by rw [D.vertexExact]; exact Or.inl p)
    have cb : c≠b := fun p=>ce (by rw [D.vertexExact]; exact Or.inr p)
    have cmp : ({a,b,c}:Set K)⊆S.val := by
      rintro k (rfl|rfl|rfl)
      · exact inc (by rw [D.vertexExact]; exact Or.inl rfl)
      · exact inc (by rw [D.vertexExact]; exact Or.inr rfl)
      · exact cs
    have card : S.val.ncard≤3 := by
      obtain ⟨u,v,w,ss⟩ := R.atMostTwoDimensional _ S.property.1
      have p := Set.ncard_insert_le u ({v,w}:Set K)
      have q := Set.ncard_insert_le v ({w}:Set K)
      rw [Set.ncard_singleton] at q
      exact (Set.ncard_mono ss).trans (by omega)
    have eq := (Set.eq_of_subset_of_ncard_le cmp
      (by rw [three_native_pair_labels_have_three_points ab ca.symm cb.symm]; exact card)).symm
    let t : R.NativeClosedTriangle := ⟨S.val,S.property.1,a,b,c,ab,ca.symm,cb.symm,eq⟩
    rcases (D.faceExact e t).1 inc with left|right
    · exact Or.inl (show x∈R.nativeBarycentricCell (D.faceFirst e).val from left ▸ (show x∈R.nativeBarycentricCell t.val from xS))
    · exact Or.inr (show x∈R.nativeBarycentricCell (D.faceSecond e).val from right ▸ (show x∈R.nativeBarycentricCell t.val from xS))

private theorem actual_two_triangle_spokes_coordinate_four_way_sum
    [Fintype K] (a b c d : K) (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (w : K→ℝ) (out : ∀j∉({a,b,c,d}:Set K),w j=0) :
    (∑j,w j)=w a+(w b+(w c+w d)) := by
  classical
  have h : (∑j∈({a,b,c,d}:Finset K),w j)=(∑j,w j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ no
    exact out j (fun p=>by
      rcases p with rfl|rfl|rfl|rfl <;> exact no (by simp))
  rw [Finset.sum_insert (by simp [ab,ac,ad]),Finset.sum_insert (by simp [bc,bd]),
    Finset.sum_insert (by simp [cd]),Finset.sum_singleton] at h
  exact h.symm

theorem the_two_actual_high_vertex_rooms_on_each_primal_edge_share_the_true_closed_interval_of_its_two_native_spokes
    [T2Space X] (e : R.RealUnorientedEdge) (ep : e∈D.primal) :
    ∃S : actualNativeAngularDiameter≃ₜ
      ↥(D.nativeTreeCutHighVertexRoom (D.vertexStart e)∩D.nativeTreeCutHighVertexRoom (D.vertexFinish e) : Set X),
      ∀t,(S t).val∈D.nativeTreeCutLow↔t.val= -1∨t.val=1 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  have shape : e.val=({a,b}:Set K) := D.vertexExact e
  obtain ⟨c,ca,cb,cface⟩ := native_triangle_retains_the_true_third_vertex_outside_its_own_recorded_edge
    (D.faceFirst e) ab (shape ▸ ((D.faceExact e (D.faceFirst e)).2 (Or.inl rfl)))
  obtain ⟨d,da,db,dface⟩ := native_triangle_retains_the_true_third_vertex_outside_its_own_recorded_edge
    (D.faceSecond e) ab (shape ▸ ((D.faceExact e (D.faceSecond e)).2 (Or.inr rfl)))
  have cd : c≠d := fun eq=>D.faceDistinct e (Subtype.ext (cface.trans (eq.symm ▸ dface.symm)))
  let T := actualNativeAngularDiameter
  let Y := D.nativeTreeCutHighVertexRoom (D.vertexStart e)∩D.nativeTreeCutHighVertexRoom (D.vertexFinish e)
  let A := ⋃t∈R.complex,actualNativeAngularCoordinateSimplex t
  let w := nativeCutWeight (R:=R)
  let α (s : ℝ) := (1-|s|/4)/2
  let L (s : ℝ) := max s 0/4
  let U (s : ℝ) := max (-s) 0/4
  let q (t : T) : K→ℝ := α t.val • actualNativeWireCoordinateUnit a+
    (α t.val • actualNativeWireCoordinateUnit b+
      (L t.val • actualNativeWireCoordinateUnit c+U t.val • actualNativeWireCoordinateUnit d))
  have pa (t : T) : q t a=α t.val := by
    simp [q,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne ab,
      actualNativeWireCoordinateUnit_of_ne ca.symm,actualNativeWireCoordinateUnit_of_ne da.symm]
  have pb (t : T) : q t b=α t.val := by
    simp [q,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne ab.symm,
      actualNativeWireCoordinateUnit_of_ne cb.symm,actualNativeWireCoordinateUnit_of_ne db.symm]
  have pc (t : T) : q t c=L t.val := by
    simp [q,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne ca,
      actualNativeWireCoordinateUnit_of_ne cb,actualNativeWireCoordinateUnit_of_ne cd]
  have pd (t : T) : q t d=U t.val := by
    simp [q,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne da,
      actualNativeWireCoordinateUnit_of_ne db,actualNativeWireCoordinateUnit_of_ne cd.symm]
  have off (t : T) (j : K) (ja : j≠a) (jb : j≠b) (jc : j≠c) (jd : j≠d) : q t j=0 := by
    simp [q,actualNativeWireCoordinateUnit_of_ne ja,actualNativeWireCoordinateUnit_of_ne jb,
      actualNativeWireCoordinateUnit_of_ne jc,actualNativeWireCoordinateUnit_of_ne jd]
  have sp (t : T) : L t.val-U t.val=t.val/4 ∧ L t.val+U t.val=|t.val|/4 := by
    rcases le_total (0:ℝ) t.val with g|g
    · have bb : -t.val≤0 := by linarith
      simp only [L,U,max_eq_left g,max_eq_right bb,abs_of_nonneg g,zero_div,sub_zero,add_zero,and_self]
    · have bb : 0≤-t.val := by linarith
      have l0 : L t.val=0 := by dsimp [L]; rw [max_eq_right g,zero_div]
      have u0 : U t.val=(-t.val)/4 := by dsimp [U]; rw [max_eq_left bb]
      constructor
      · rw [l0,u0] <;> ring
      · rw [l0,u0,zero_add,abs_of_nonpos g]
  have lower (t : T) : (3:ℝ)/8≤α t.val := by
    have abs1 : |t.val|≤1 := abs_le.mpr t.property
    dsimp [α]
    linarith only [abs1]
  have nn (t : T) (j : K) : 0≤q t j := by
    by_cases ja : j=a
    · rw [ja,pa]; linarith only [lower t]
    by_cases jb : j=b
    · rw [jb,pb]; linarith only [lower t]
    by_cases jc : j=c
    · rw [jc,pc]; exact div_nonneg (le_max_right _ _) (by norm_num)
    by_cases jd : j=d
    · rw [jd,pd]; exact div_nonneg (le_max_right _ _) (by norm_num)
    rw [off t j ja jb jc jd]
  have total (t : T) : (∑j,q t j)=1 := by
    rw [actual_two_triangle_spokes_coordinate_four_way_sum a b c d ab ca.symm da.symm cb.symm db.symm cd _ (fun j hj=>
      off t j (fun e=>hj (Or.inl e)) (fun e=>hj (Or.inr (Or.inl e)))
        (fun e=>hj (Or.inr (Or.inr (Or.inl e)))) (fun e=>hj (Or.inr (Or.inr (Or.inr e))))),pa,pb,pc,pd]
    obtain ⟨_,h⟩ := sp t
    dsimp [α]
    linarith only [h]
  have live (t : T) : q t∈A := by
    rcases le_total (0:ℝ) t.val with h|h
    · refine mem_iUnion.mpr ⟨(D.faceFirst e).val,mem_iUnion.mpr ⟨(D.faceFirst e).property.1,?_⟩⟩
      apply (Set.ext_iff.mp
        (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support _)
        (q t)).2
      refine ⟨nn t,total t,fun j out=>?_⟩
      rw [cface] at out
      by_cases hd : j=d
      · have nt : -t.val≤0 := by linarith
        rw [hd,pd]
        simp [U,max_eq_right nt]
      · exact off t j (fun p=>out (Or.inl p)) (fun p=>out (Or.inr (Or.inl p))) (fun p=>out (Or.inr (Or.inr p))) hd
    · refine mem_iUnion.mpr ⟨(D.faceSecond e).val,mem_iUnion.mpr ⟨(D.faceSecond e).property.1,?_⟩⟩
      apply (Set.ext_iff.mp
        (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support _)
        (q t)).2
      refine ⟨nn t,total t,fun j out=>?_⟩
      rw [dface] at out
      by_cases hc : j=c
      · rw [hc,pc]
        simp [L,max_eq_right h]
      · exact off t j (fun p=>out (Or.inl p)) (fun p=>out (Or.inr (Or.inl p))) hc (fun p=>out (Or.inr (Or.inr p)))
  let f (t : T) := R.sameCarrier.symm (⟨q t,live t⟩:A)
  have read (t : T) : w (f t)=q t := congrArg Subtype.val (R.sameCarrier.apply_symm_apply _)
  have inside (t : T) : f t∈Y :=
    (D.the_actual_closed_primal_edge_intersections_are_exactly_the_two_maximal_weight_rooms_at_their_common_middle_spoke _ _
      (D.vertexDistinct e) _).2 ⟨e,ep,shape,by
      change w (f t) a=w (f t) b
      rw [read,pa,pb],by
      change (3:ℝ)/8≤w (f t) a
      rw [read,pa]
      exact lower t⟩
  let F (t : T) : Y := ⟨f t,inside t⟩
  have Fc : Continuous F := by
    apply Continuous.subtype_mk
    apply R.sameCarrier.symm.continuous.comp
    apply Continuous.subtype_mk
    dsimp only [q,α,L,U]
    fun_prop
  have Fi : Injective F := by
    intro t u eq
    have two : q t=q u := by rw [←read,←read,show f t=f u from congrArg Subtype.val eq]
    have c := congrFun two c
    have d := congrFun two d
    rw [pc,pc] at c
    rw [pd,pd] at d
    exact Subtype.ext (by linarith only [c,d,(sp t).1,(sp u).1])
  have Fs : Surjective F := by
    intro x
    let p := w x.val
    obtain ⟨_,_,_,tie,lo⟩ :=
      (D.the_actual_closed_primal_edge_intersections_are_exactly_the_two_maximal_weight_rooms_at_their_common_middle_spoke _ _
        (D.vertexDistinct e) x.val).1 x.property
    have ha : 0<p a := by linarith only [lo]
    have hb : 0<p b := by linarith only [lo,tie]
    have firstOrSecond := D.native_pair_of_positive_edge_weights_stays_in_one_of_its_two_actual_closed_triangles e ha hb
    have finish (hx : p c=0∨p d=0) (off : ∀ j∉({a,b,c,d}:Set K),p j=0)
        (nn : ∀ j,0≤p j) (all : (∑j,p j)=1) :
        ∃t : T,F t=x := by
      have sum := actual_two_triangle_spokes_coordinate_four_way_sum a b c d ab ca.symm da.symm cb.symm db.symm cd p off
      have bounds : 4*(p c-p d)∈Icc (-1:ℝ) 1 := by
        exact ⟨by linarith only [lo,tie,sum,all,nn c,nn d],by linarith only [lo,tie,sum,all,nn c,nn d]⟩
      let t : T := ⟨4*(p c-p d),bounds⟩
      have th : L t.val=p c ∧ U t.val=p d := by
        rcases hx with cc|dd
        · have m : t.val≤0 := by change 4*(p c-p d)≤0; linarith only [cc,nn d]
          have nt : 0≤ -t.val := by linarith
          dsimp only [L,U]
          rw [max_eq_right m,max_eq_left nt]
          change (0:ℝ)/4=p c ∧ -(4*(p c-p d))/4=p d
          constructor <;> linarith only [cc]
        · have m : 0≤t.val := by change 0≤4*(p c-p d); linarith only [dd,nn c]
          have nt : -t.val≤0 := by linarith
          dsimp only [L,U]
          rw [max_eq_left m,max_eq_right nt]
          change 4*(p c-p d)/4=p c ∧ (0:ℝ)/4=p d
          constructor <;> linarith only [dd]
      have al : α t.val=p a := by
        have h := (sp t).2
        rw [th.1,th.2] at h
        change (1-|t.val|/4)/2=p a
        linarith only [h,sum,all,tie]
      refine ⟨t,Subtype.ext (R.sameCarrier.injective (Subtype.ext ?_))⟩
      rw [show (R.sameCarrier (F t).val).val=q t from read t]
      change q t=p
      funext j
      by_cases ja : j=a
      · rw [ja,pa,al]
      by_cases jb : j=b
      · rw [jb,pb,al]; exact tie
      by_cases jc : j=c
      · rw [jc,pc,th.1]
      by_cases jd : j=d
      · rw [jd,pd,th.2]
      rw [show q t j=0 from by
        simp [q,actualNativeWireCoordinateUnit_of_ne ja,actualNativeWireCoordinateUnit_of_ne jb,
          actualNativeWireCoordinateUnit_of_ne jc,actualNativeWireCoordinateUnit_of_ne jd],
        off j (by rintro (rfl|rfl|rfl|rfl); exact ja rfl; exact jb rfl; exact jc rfl; exact jd rfl)]
    rcases firstOrSecond with first|second
    · have dt := nativeCutWeight_data (R:=R) first
      refine finish (Or.inr (dt.2.2 d (by rw [cface]; rintro (h|h|h); exact da h; exact db h; exact cd h.symm))) (fun j hj=>dt.2.2 j ?_) dt.1 dt.2.1
      rw [cface]
      rintro (rfl|rfl|rfl)
      · exact hj (Or.inl rfl)
      · exact hj (Or.inr (Or.inl rfl))
      · exact hj (Or.inr (Or.inr (Or.inl rfl)))
    · have dt := nativeCutWeight_data (R:=R) second
      refine finish (Or.inl (dt.2.2 c (by rw [dface]; rintro (h|h|h); exact ca h; exact cb h; exact cd h))) (fun j hj=>dt.2.2 j ?_) dt.1 dt.2.1
      rw [dface]
      rintro (rfl|rfl|rfl)
      · exact hj (Or.inl rfl)
      · exact hj (Or.inr (Or.inl rfl))
      · exact hj (Or.inr (Or.inr (Or.inr rfl)))
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := (show Continuous (Equiv.ofBijective F ⟨Fi,Fs⟩) from Fc).homeoOfEquivCompactToT2
  refine ⟨E,?_⟩
  intro t
  change f t∈D.nativeTreeCutLow↔_
  constructor
  · intro low
    have small := low.2 e ep
    change (w (f t) a+w (f t) b)≤(3:ℝ)/4 at small
    rw [read,pa,pb] at small
    have abs1 : |t.val|=1 := by
      have l := abs_le.mpr t.property
      dsimp [α] at small
      linarith only [l,small]
    by_cases t0 : 0≤t.val
    · exact Or.inr (by rwa [abs_of_nonneg t0] at abs1)
    · have neg : t.val<0 := lt_of_not_ge t0
      rw [abs_of_neg neg] at abs1
      exact Or.inl (by linarith only [abs1])
  · intro atEnd
    have abs1 : |t.val|=1 := by rcases atEnd with atEnd|atEnd <;> rw [atEnd] <;> norm_num
    have aw : w (f t) a=(3:ℝ)/8 := by rw [read,pa]; dsimp [α]; rw [abs1]; norm_num
    have ma := (inside t).1.2
    refine ⟨fun j=>(ma j).trans (by change w (f t) a≤_; rw [aw]; norm_num),fun k _=>?_⟩
    change (w (f t) (D.vertexStart k).val+w (f t) (D.vertexFinish k).val)≤(3:ℝ)/4
    have aa : w (f t) (D.vertexStart k).val≤(3:ℝ)/8 := (ma _).trans_eq aw
    have bb : w (f t) (D.vertexFinish k).val≤(3:ℝ)/8 := (ma _).trans_eq aw
    linarith only [aa,bb]

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.the_two_actual_high_vertex_rooms_on_each_primal_edge_share_the_true_closed_interval_of_its_two_native_spokes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
