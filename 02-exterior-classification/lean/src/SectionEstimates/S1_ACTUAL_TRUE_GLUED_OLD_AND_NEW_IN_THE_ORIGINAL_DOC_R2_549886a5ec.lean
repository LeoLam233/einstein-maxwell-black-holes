import TOD4_S1_ACTUAL_CLOSED_ARC_NO_REVERSE_SIDE_AT_CONTINUOUS_JOINS
import TOD4_S1_ACTUAL_TIMELIKE_CUT_CLOCK_CROSSES_WITH_ONLY_INTERIOR_VELOCITY_R3
import INPUT_FOUNDATION

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- At the genuine local zero of any member of the atlas a
physical future-causal piece crosses between the same two
open sides in the original DOC. The clocks need not glue
as real functions, and no lifting of the causal piece across
artificial boundaries is used. -/
theorem ClassificationInput.actualS1_genuine_open_sides_and_local_physical_strict_definitions_keep_every_original_causal_piece_in_the_future_side
    (H : ClassificationInput (M:=M) (S:=S))
    (P F G : Set H.outside)
    (Po : IsOpen P) (Fo : IsOpen F) (PF : Disjoint P F) (all : P∪F∪G=univ)
    (clock : ∀ z∈G,∃ (O : Set M) (d : M→ℝ),IsOpen O∧z.val∈O∧d z.val=0∧
      ContMDiffOn STModel RModel 1 d O ∧
      (∀ y : H.outside,y.val∈O→(d y.val<0↔y∈P)∧(0<d y.val↔y∈F)) ∧
      ∀ y∈O,∀ v : TVec y,FutureCausal H.g H.timeDirection y v→(0:ℝ)<(mfderiv STModel RModel d y v : ℝ)) :
    ∀ x y : H.outside,CausalPieceIn H.g H.timeDirection H.outside x y→x∈F∪G→y∈F := by
  classical
  intro x y R X
  obtain ⟨c,c₀,c₁,cD,cC,der⟩ := R
  let I := Icc (0:ℝ) 1
  let e (t : ℝ) : H.outside := if h : c t∈H.outside then ⟨c t,h⟩ else x
  have E (t : ℝ) (T : t∈I) : (e t).val=c t := by unfold e; rw [dite_eq_left (cD T)]
  have eC : ContinuousOn e I := by
    rw [continuousOn_iff_continuous_domRestrict]
    have A : Continuous (fun t : I=>c t.val) := continuousOn_iff_continuous_domRestrict.mp cC
    refine (A.subtype_mk (fun t : I=>cD t.property)).congr ?_
    intro t
    exact Subtype.ext ((E t.val t.property).symm)
  have e₀ : e 0=x := Subtype.ext ((E 0 ⟨le_rfl,zero_le_one⟩).trans c₀)
  have e₁ : e 1=y := Subtype.ext ((E 1 ⟨zero_le_one,le_rfl⟩).trans c₁)
  have cross (q : ℝ) (Q : q∈I) (Gq : e q∈G) :
    (∀ᶠ t in 𝓝[<] q,t∈I→e t∈P)∧(∀ᶠ t in 𝓝[>] q,t∈I→e t∈F) := by
    obtain ⟨O,d,Oo,qO,d₀,dS,signs,pos⟩ := clock (e q) Gq
    let f : ℝ→ℝ := d∘c
    have qO' : c q∈O := (E q Q) ▸ qO
    have f₀ : f q=0 := by change d (c q)=0; rwa [← E q Q]
    have V : ∀ᶠ t in 𝓝 q,t∈I→c t∈O := by
      rw [←eventually_nhdsWithin_iff]
      exact (cC q Q).tendsto.eventually (Oo.eventually_mem qO')
    have FC : ∀ᶠ t in 𝓝 q,t∈I→ContinuousWithinAt f I t := V.mono fun t v T=>
      (dS.contMDiffAt (Oo.mem_nhds (v T))).continuousAt.comp_continuousWithinAt (cC t T)
    have FP : ∀ᶠ t in 𝓝 q,t∈Ioo (0:ℝ) 1→∃ a>0,HasDerivAt f a t := by
      filter_upwards [V] with t v T
      obtain ⟨Ct,Ft⟩ := der t T
      have Y := v (Ioo_subset_Icc_self T)
      have dD : MDifferentiableAt STModel RModel d (c t) :=
        (dS.contMDiffAt (Oo.mem_nhds Y)).mdifferentiableAt (by simp)
      have df : DifferentiableAt ℝ f t := mdifferentiableAt_iff_differentiableAt.mp (dD.comp t Ct)
      have eq : deriv f t=mfderiv STModel RModel d (c t) (velocity c t) := by
        have A := congrArg (fun F : ℝ→L[ℝ]ℝ=>F 1) (mfderiv_comp t dD Ct)
        change (mfderiv RModel RModel f t (show TangentSpace RModel t from (1:ℝ)) : ℝ) =
          (mfderiv STModel RModel d (c t) (velocity c t) : ℝ) at A
        rw [mfderiv_eq_fderiv] at A
        rw [df.hasFDerivAt.hasDerivAt.deriv]
        exact A
      refine ⟨deriv f t,?_,df.hasDerivAt⟩
      rw [eq]
      exact pos (c t) Y (velocity c t) Ft
    obtain ⟨L,U⟩ := actualS1_same_oriented_clock_crosses_using_only_interior_derivative f 0 1 q Q FC f₀ FP
    refine ⟨?_,?_⟩
    · filter_upwards [L,V.filter_mono nhdsWithin_le_nhds] with t l v T
      exact ((signs (e t) ((E t T).symm ▸ v T)).1).mp (by rw [E t T]; exact l T)
    · filter_upwards [U,V.filter_mono nhdsWithin_le_nhds] with t u v T
      exact ((signs (e t) ((E t T).symm ▸ v T)).2).mp (by rw [E t T]; exact u T)
  have finish (a : ℝ) (A : a∈I) (start : e a∈F) : e 1∈F :=
    actualS1_closed_arc_cannot_leave_original_future_open_side P F G Po Fo PF all
      e a 1 A.2 (eC.mono (Icc_subset_Icc_left A.1))
      (fun t T _ Z=>(cross t (Icc_subset_Icc_left A.1 T) Z).1.mono fun u U V=>U (Icc_subset_Icc_left A.1 V))
      start
  rw [←e₁]
  rcases X with F₀|G₀
  · exact finish 0 ⟨le_rfl,zero_le_one⟩ (e₀.symm ▸ F₀)
  · have G' := (cross 0 ⟨le_rfl,zero_le_one⟩ (e₀.symm ▸ G₀)).2
    have A : ∀ᶠ t in 𝓝 (0:ℝ),t<1 := Iio_mem_nhds zero_lt_one
    have U : ∀ᶠ t in 𝓝[>] (0:ℝ),t<1 := A.filter_mono nhdsWithin_le_nhds
    have B : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    obtain ⟨t,Ft,L,U⟩ := (G'.and (B.and U)).exists
    exact finish t ⟨L.le,U.le⟩ (Ft ⟨L.le,U.le⟩)

/-- The true band interface stays acausal after passing from a
single physical piece to the relative DOC's finite causal
chains. Connected components inherit the same conclusion. -/
theorem ClassificationInput.actualS1_genuine_glued_old_and_new_sides_with_strict_local_crossing_have_acausal_interface
    (H : ClassificationInput (M:=M) (S:=S))
    (P F : Set H.outside)
    (piece : ∀ x y : H.outside,CausalPieceIn H.g H.timeDirection H.outside x y→
      x∈F∪(P∪F)ᶜ→y∈F) :
    ∀ x y : H.outside,x∈(P∪F)ᶜ→y∈(P∪F)ᶜ→CausalIn H.g H.timeDirection H.outside x y→x=y := by
  intro x y X Y C
  have N : x=y∨y∈F := by
    clear Y
    induction C with
    | refl => exact Or.inl rfl
    | @tail z w C R IH =>
      exact Or.inr (piece z w R (IH.elim (fun E=>Or.inr (E ▸ X)) Or.inl))
  exact N.elim id (fun E=>(Y (Or.inr E)).elim)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_genuine_open_sides_and_local_physical_strict_definitions_keep_every_original_causal_piece_in_the_future_side
#print axioms EMClassification.ClassificationInput.actualS1_genuine_glued_old_and_new_sides_with_strict_local_crossing_have_acausal_interface

