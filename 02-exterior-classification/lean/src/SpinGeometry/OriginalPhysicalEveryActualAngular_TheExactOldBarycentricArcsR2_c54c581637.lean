import C30RSeatSpin.OriginalPhysicalTheClosedUnitIntervalPiecesOfTheSameOrderedAngularCycleHaveExactlyTheirNativeCircleFibresR2
import C30RSeatSpin.OriginalPhysicalTwoTrueClosedAngularDisksWithTheirSameRimRecognizeTheSameCarrierAsTheTopologicalSphereR5

/-! Realize the actual ordered native graph by its original barycentric
arcs. The standard circle and the old link are two quotients of the same
finite collection of those closed intervals with exactly the same
fibres. In particular the homeomorphism retains the whole old link and
not just an abstract complex or a representative angular parametrization. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators unitInterval
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
namespace ActualOriginalAngularFiniteSimplicialRealization
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}

private theorem original_circle_cycle_has_distinct_next_index {n : ℕ} (n3 : 3≤n) (i : Fin n) :
    actualNativeCycleNext i≠i := by
  intro bad
  have h : (i.val+1)%n=i.val := congrArg (fun t : Fin n=>t.val) bad
  by_cases lo : i.val+1<n
  · rw [Nat.mod_eq_of_lt lo] at h
    omega
  · have b : i.val+1=n := by have l := i.isLt; omega
    rw [b,Nat.mod_self] at h
    omega

private theorem angular_native_link_has_only_actual_singleton_and_edge_supports
    (v : R.ActiveVertex)
    (L : ActualOriginalAngularFiniteSimplicialRealization K (R.nativeOriginalLink v))
    (lc : L.complex=R.actualNativeOriginalVertexLinkComplex v) :
    ∀s∈L.complex,s.ncard≤2 := by
  letI : Finite K := R.labelsFinite
  intro s hs
  have h : s∈R.actualNativeOriginalVertexLinkComplex v := lc ▸ hs
  obtain ⟨a,b,c,sub⟩ := R.atMostTwoDimensional _ h.2
  have l := Set.ncard_mono sub
  have r : ({a,b,c}:Set K).ncard≤3 := by
    have p := Set.ncard_insert_le a ({b,c}:Set K)
    have q := Set.ncard_insert_le b ({c}:Set K)
    rw [Set.ncard_singleton] at q
    omega
  rw [Set.ncard_insert_of_notMem h.1] at l
  omega

theorem the_actual_native_link_is_a_whole_circle_and_its_each_ordered_arc_reads_the_same_old_two_weights
    [T2Space X] [ChartedSpace OriginalNativeAnglePlane X]
    (D : ActualNativeAngularTreeCotree R) (v : R.ActiveVertex) :
    ∃ C : R.nativeOriginalLink v ≃ₜ ActualAngularDiskRim,
      ∃ n : ℕ,∃ H : AddCircle (n:ℝ)≃ₜ R.nativeOriginalLink v,
      ∃ a : Fin n→K, (3≤n ∧ Injective a) ∧
      ∀ p : Fin n×unitInterval,(R.sameCarrier (H (actualNativeCyclePhase p)).val).val=
        (1-p.2.val) • actualNativeWireCoordinateUnit (a p.1)+
          p.2.val • actualNativeWireCoordinateUnit (a (actualNativeCycleNext p.1)) := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨L,lc,Lread,start,walk,cy,full,ee⟩ :=
    R.the_same_original_native_vertex_link_is_one_entire_actual_cycle_with_the_parent_coordinates D v
  obtain ⟨V,E,_,ed⟩ := an_actual_cycle_cover_has_one_ordered_parametrization_of_its_whole_real_vertex_and_edge_tables walk cy full ee
  let n := walk.length
  have n3 : 3≤n := cy.three_le_length
  have n0 : 0<n := by omega
  letI : Fact (0<(n:ℝ)) := ⟨by exact_mod_cast n0⟩
  let T := Fin n×unitInterval
  let a (i : Fin n) := (V i).val
  let b (i : Fin n) := a (actualNativeCycleNext i)
  have ainj : Injective a := fun i j eq=>V.injective (Subtype.ext eq)
  have ne (i : Fin n) : a i≠b i :=
    fun eq=>original_circle_cycle_has_distinct_next_index n3 i ((ainj eq).symm)
  let q (p : T) : K→ℝ := (1-p.2.val) • actualNativeWireCoordinateUnit (a p.1)+
    p.2.val • actualNativeWireCoordinateUnit (b p.1)
  have left (p : T) : q p (a p.1)=1-p.2.val := by
    simp [q,actualNativeWireCoordinateUnit_of_ne (ne _),actualNativeWireCoordinateUnit_self]
  have right (p : T) : q p (b p.1)=p.2.val := by
    simp [q,actualNativeWireCoordinateUnit_of_ne (ne _).symm,actualNativeWireCoordinateUnit_self]
  have absent (p : T) (k : K) (ha : k≠a p.1) (hb : k≠b p.1) : q p k=0 := by
    simp [q,actualNativeWireCoordinateUnit_of_ne ha,actualNativeWireCoordinateUnit_of_ne hb]
  have at0 (p : T) (hp : p.2.val=0) : q p=actualNativeWireCoordinateUnit (a p.1) := by
    simp [q,hp]
  have at1 (p : T) (hp : p.2.val=1) : q p=actualNativeWireCoordinateUnit (b p.1) := by
    simp [q,hp]
  have ready (p : T) : q p∈actualNativeAngularCoordinateSimplex (E p.1).val := by
    apply (Set.ext_iff.mp (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support (E p.1).val) (q p)).2
    have sums : (∑ j∈({a p.1,b p.1}:Finset K),q p j)=(∑j,q p j) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact absent p j (fun h=>hj (by simp [h])) (fun h=>hj (by simp [h]))
    refine ⟨?_,?_,?_⟩
    · intro k
      by_cases ka : k=a p.1
      · rw [ka,left]; exact sub_nonneg.mpr p.2.property.2
      · by_cases kb : k=b p.1
        · rw [kb,right]; exact p.2.property.1
        · rw [absent p k ka kb]
    · rw [←sums,Finset.sum_insert (by simp [ne]),Finset.sum_singleton,left,right]
      ring
    · intro k hk
      rw [ed] at hk
      exact absent p k (fun e=>hk (Or.inl e)) (fun e=>hk (Or.inr e))
  let A := ⋃s∈L.complex,actualNativeAngularCoordinateSimplex s
  let g (p : T) : R.nativeOriginalLink v := L.sameCarrier.symm
    (⟨q p,mem_iUnion.mpr ⟨(E p.1).val,mem_iUnion.mpr ⟨(E p.1).property.1,ready p⟩⟩⟩:A)
  have gRead (p : T) : (L.sameCarrier (g p)).val=q p := by
    dsimp [g]
    rw [L.sameCarrier.apply_symm_apply]
  have gC : Continuous g := by
    apply L.sameCarrier.symm.continuous.comp
    apply Continuous.subtype_mk
    have ac : Continuous (fun i : Fin n=>actualNativeWireCoordinateUnit (a i)) := continuous_of_discreteTopology
    have bc : Continuous (fun i : Fin n=>actualNativeWireCoordinateUnit (b i)) := continuous_of_discreteTopology
    have rc : Continuous (fun p : T=>p.2.val) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub rc).smul (ac.comp continuous_fst)).add (rc.smul (bc.comp continuous_fst))
  have extRead (p q₀ : T) : g p=g q₀↔q p=q q₀ := by
    constructor
    · intro h
      rw [←gRead p,←gRead q₀,h]
    · intro h
      exact L.sameCarrier.injective (Subtype.ext ((gRead p).trans (h.trans (gRead q₀).symm)))
  have localShape (p : T) (hr : 0<p.2.val ∧ p.2.val<1) :
      {j | 0<q p j}=(E p.1).val := by
    ext j
    rw [ed]
    change 0<q p j ↔ j=a p.1 ∨ j=b p.1
    constructor
    · intro h
      by_cases l : j=a p.1
      · exact Or.inl l
      · by_cases r : j=b p.1
        · exact Or.inr r
        · rw [absent p j l r] at h; exact (lt_irrefl _ h).elim
    · rintro (rfl|rfl)
      · rw [left]; linarith only [hr.2]
      · rw [right]; exact hr.1
  let endpoint (p : T) (i : Fin n) : Prop :=
    (p.2.val=0 ∧ p.1=i)∨(p.2.val=1 ∧ actualNativeCycleNext p.1=i)
  have each (p : T) : (0<p.2.val ∧ p.2.val<1)∨∃i,endpoint p i := by
    by_cases zero : p.2.val=0
    · exact Or.inr ⟨p.1,Or.inl ⟨zero,rfl⟩⟩
    · by_cases one : p.2.val=1
      · exact Or.inr ⟨actualNativeCycleNext p.1,Or.inr ⟨one,rfl⟩⟩
      · exact Or.inl ⟨lt_of_le_of_ne p.2.property.1 (Ne.symm zero),lt_of_le_of_ne p.2.property.2 one⟩
  have endCoord (p : T) (i : Fin n) (ep : endpoint p i) : q p=actualNativeWireCoordinateUnit (a i) := by
    rcases ep with ⟨hp,hi⟩|⟨hp,hi⟩
    · rw [at0 p hp,hi]
    · rw [at1 p hp]
      exact congrArg (fun j=>actualNativeWireCoordinateUnit (a j)) hi
  have endPhase (p : T) (i : Fin n) (ep : endpoint p i) :
      actualNativeCyclePhase p=actualNativeCyclePhase (i,0) := by
    apply (actual_native_unit_edges_agree_on_the_circle_exactly_at_equal_parameters_or_at_their_intended_shared_endpoint n0 p (i,0)).2
    rcases ep with ⟨hp,hi⟩|⟨hp,hi⟩
    · exact Or.inl (Prod.ext hi (Subtype.ext hp))
    · exact Or.inr (Or.inl ⟨hp,rfl,hi⟩)
  have edgeNoPoint (p : T) (i : Fin n) (hp : 0<p.2.val ∧ p.2.val<1)
      (h : q p=actualNativeWireCoordinateUnit (a i)) : False := by
    have k : a p.1=a i := by
      by_contra no
      have ev := congrFun h (a p.1)
      rw [left,actualNativeWireCoordinateUnit_of_ne no] at ev
      linarith only [ev,hp.2]
    have l : b p.1≠a i := fun eq=>ne _ (k.trans eq.symm)
    have ev := congrFun h (b p.1)
    rw [right,actualNativeWireCoordinateUnit_of_ne l] at ev
    linarith only [ev,hp.1]
  have same (p w : T) : actualNativeCyclePhase p=actualNativeCyclePhase w↔g p=g w := by
    rw [extRead]
    constructor
    · intro equal
      rcases (actual_native_unit_edges_agree_on_the_circle_exactly_at_equal_parameters_or_at_their_intended_shared_endpoint n0 p w).1 equal with rfl|h|h
      · rfl
      · rw [at1 p h.1,at0 w h.2.1]
        exact congrArg (fun j=>actualNativeWireCoordinateUnit (a j)) h.2.2
      · rw [at1 w h.1,at0 p h.2.1]
        exact congrArg (fun j=>actualNativeWireCoordinateUnit (a j)) h.2.2.symm
    · intro equal
      rcases each p with pi|⟨i,ip⟩ <;> rcases each w with wi|⟨j,jw⟩
      · have s : (E p.1).val=(E w.1).val := by
          rw [←localShape p pi,←localShape w wi,equal]
        have both : p.1=w.1 := E.injective (Subtype.ext s)
        have pay := congrFun equal (b p.1)
        rw [right] at pay
        have k : b p.1=b w.1 := congrArg b both
        rw [k,right] at pay
        exact congrArg actualNativeCyclePhase (Prod.ext both (Subtype.ext pay))
      · exact (edgeNoPoint p j pi (equal.trans (endCoord w j jw))).elim
      · exact (edgeNoPoint w i wi (equal.symm.trans (endCoord p i ip))).elim
      · rw [endCoord p i ip,endCoord w j jw] at equal
        have l : i=j := ainj (by
          by_contra h
          have e := congrFun equal (a i)
          rw [actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne h] at e
          norm_num at e)
        rw [endPhase p i ip,endPhase w j jw,l]
  have cover : Surjective g := by
    intro x
    let z := L.nativeActualSimplexAt x
    let u := ActualNativeAngularTreeCotree.nativeCutWeight (R:=L) x
    have data := ActualNativeAngularTreeCotree.nativeCutWeight_data (R:=L) z.property.2
    let P : Set K := {j | 0<u j}
    have incl : P⊆z.val := fun j hj=>L.nativePositiveLabel_is_in_every_true_simplex_carrier z.property.2 hj
    have dim : P.ncard≤2 := (Set.ncard_mono incl).trans
      (angular_native_link_has_only_actual_singleton_and_edge_supports v L lc z.val z.property.1)
    have ex : ∃j,j∈P := by
      by_contra! no
      have zero (j : K) : u j=0 := le_antisymm (le_of_not_gt (no j)) (data.1 j)
      have sum : (∑j,u j)=1 := data.2.1
      simp [zero] at sum
    obtain ⟨j,jp⟩ := ex
    have zeroOutside (k : K) (hk : k∉P) : u k=0 :=
      le_antisymm (le_of_not_gt hk) (data.1 k)
    have gAt {p : T} (hh : q p=u) : g p=x :=
      L.sameCarrier.injective (Subtype.ext ((gRead p).trans hh))
    by_cases nex : ∃k∈P,k≠j
    · obtain ⟨k,kp,kj⟩ := nex
      have sub : ({j,k}:Set K)⊆P := by
        rintro z (rfl|rfl)
        · exact jp
        · exact kp
      have sym := (Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair kj.symm]; exact dim)).symm
      let e : L.RealUnorientedEdge := ⟨{j,k},L.everyFacePresent _ z.property.1 _ (sub.trans incl),j,k,kj.symm,rfl⟩
      obtain ⟨i,ie⟩ := E.surjective e
      have pair : P={a i,b i} := by
        have ei : (E i).val=({a i,b i}:Set K) := ed i
        rw [←ei]
        rw [ie]
        exact sym
      have pairSum : u (a i)+u (b i)=1 := by
        have sum : (∑l∈({a i,b i}:Finset K),u l)=(∑ l,u l) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro l _ no
          apply zeroOutside
          rw [pair]
          rintro (rfl|rfl) <;> exact no (by simp)
        rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton] at sum
        exact sum.trans data.2.1
      let p : T := (i,⟨u (b i),data.1 _,by linarith only [pairSum,data.1 (a i)]⟩)
      refine ⟨p,gAt ?_⟩
      funext l
      by_cases la : l=a i
      · rw [la,show q p (a i)=1-u (b i) from left p]
        linarith only [pairSum]
      · by_cases lb : l=b i
        · rw [lb]; exact right p
        · rw [absent p l la lb]
          exact (zeroOutside l (fun hl=>((pair ▸ hl) : l∈({a i,b i}:Set K)).elim la lb)).symm
    · have vanish (l : K) (lj : l≠j) : u l=0 := zeroOutside l (fun hl=>nex ⟨l,hl,lj⟩)
      let y : L.ActiveVertex := ⟨j,L.everyFacePresent _ z.property.1 _ (singleton_subset_iff.mpr (incl jp))⟩
      obtain ⟨i,ie⟩ := V.surjective y
      have name : a i=j := congrArg Subtype.val ie
      have v1 : u j=1 := by
        have sum : (∑l,u l)=u j :=
          Finset.sum_eq_single j (fun k _ h=>vanish k h) (fun p=>(p (Finset.mem_univ _)).elim)
        exact sum.symm.trans data.2.1
      refine ⟨(i,0),gAt ?_⟩
      rw [at0 _ rfl,name]
      funext l
      by_cases lj : l=j
      · rw [lj,v1,actualNativeWireCoordinateUnit_self]
      · rw [vanish l lj,actualNativeWireCoordinateUnit_of_ne lj]
  let phase := actualNativeCyclePhase (n:=n)
  have phaseC := actual_native_closed_cycle_phase_is_continuous n
  have phaseS := actual_native_closed_cycle_phase_covers_every_point_of_the_real_circle n n0
  let F (c : AddCircle (n:ℝ)) := g (Classical.choose (phaseS c))
  have Fphase (p : T) : F (phase p)=g p :=
    (same _ _).1 (Classical.choose_spec (phaseS (phase p)))
  have Fc : Continuous F := by
    apply (phaseC.isClosedMap.isQuotientMap phaseC phaseS).continuous_iff.mpr
    have h : F ∘ phase=g := funext Fphase
    rw [h]
    exact gC
  have Fi : Injective F := by
    intro x y h
    obtain ⟨p,rfl⟩ := phaseS x
    obtain ⟨w,rfl⟩ := phaseS y
    exact (same p w).2 ((Fphase p).symm.trans (h.trans (Fphase w)))
  have Fs : Surjective F := by
    intro x
    obtain ⟨p,rfl⟩ := cover x
    exact ⟨phase p,Fphase p⟩
  let H := (show Continuous (Equiv.ofBijective F ⟨Fi,Fs⟩) from Fc).homeoOfEquivCompactToT2
  let U : AddCircle (n:ℝ)≃ₜ ActualAngularDiskRim :=
    AddCircle.homeomorphCircle (ne_of_gt (Fact.out : 0<(n:ℝ)))
  refine ⟨H.symm.trans U,n,H,a,⟨n3,ainj⟩,?_⟩
  intro p
  have phy : H (phase p)=g p := Fphase p
  show (R.sameCarrier (H (phase p)).val).val=q p
  rw [phy,←Lread,gRead]

end ActualOriginalAngularFiniteSimplicialRealization
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_actual_native_link_is_a_whole_circle_and_its_each_ordered_arc_reads_the_same_old_two_weights
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
