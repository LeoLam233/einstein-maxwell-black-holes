import integration_tod3.SpinActualTheRealCompactSeamUsesFiniteCrossingNativeChartsAndNoTestSpecificFieldExtension

/-! The scalar normal contractions of the true original Maxwell
fields can have local representatives on crossing charts without
a globally extended Maxwell field. Their values on the closed
physical half are uniquely determined from the open side, because
the true seam belongs to the closure of that side. This glues
scalar values only; no compatibility of off-side derivative jets
is needed. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [T2Space S]

theorem actual_spin_the_genuine_small_normal_product_reaches_its_original_face_from_strictly_inside_the_same_open_half
    {Ω : Type*} [TopologicalSpace Ω] (U : Set M) (s : M→ℝ) (side : U={x|0<s x}) (ι : Ω×ℝ→M)
    (ic : ContinuousOn ι ((univ : Set Ω)×ˢIcc (0:ℝ) 2))
    (read : ∀ a l,l∈Icc (0:ℝ) 2→s (ι (a,l))=l) :
    ι '' ((univ : Set Ω)×ˢIcc (0:ℝ) 2)⊆closure U := by
  rintro x ⟨⟨a,l⟩,⟨_,hl⟩,rfl⟩
  by_cases e : l=0
  · subst l
    let z := fun n : ℕ=>(1:ℝ)/((n:ℝ)+1)
    have zp (n : ℕ) : 0<z n := by dsimp only [z];positivity
    have zb (n : ℕ) : z n∈Icc (0:ℝ) 2 := by
      refine ⟨(zp n).le,le_trans ?_ (by norm_num : (1:ℝ)≤2)⟩
      change (1:ℝ)/((n:ℝ)+1)≤1
      rw [div_le_one₀ (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have Z : Tendsto z atTop (𝓝[Icc (0:ℝ) 2] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall zb⟩
    have J : ContinuousOn (fun t=>ι (a,t)) (Icc (0:ℝ) 2) :=
      ic.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h=>⟨mem_univ _,h⟩)
    have J₀ := (J 0 (show (0:ℝ)∈Icc (0:ℝ) 2 from ⟨le_rfl,by norm_num⟩)).tendsto
    apply isClosed_closure.mem_of_tendsto (J₀.comp Z)
    refine Eventually.of_forall fun n=>subset_closure ?_
    rw [side]
    change 0<s (ι (a,z n))
    rw [read a _ (zb n)]
    exact zp n
  · apply subset_closure
    rw [side]
    change 0<s (ι (a,l))
    rw [read a l hl]
    exact lt_of_le_of_ne hl.1 (fun h=>e h.symm)

theorem actual_spin_two_continuous_native_scalar_representatives_of_the_same_original_open_side_have_the_same_value_at_each_true_boundary_point
    (U O : Set M) (Oo : IsOpen O) (p : M) (pU : p∈closure U) (pO : p∈O)
    (f g : M→S) (fc : ContinuousOn f O) (gc : ContinuousOn g O) (same : EqOn f g (U∩O)) :
    f p=g p := by
  let l := 𝓝[U] p
  let _ : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp pU
  have hO : ∀ᶠ x in l,x∈O := (nhdsWithin_le_nhds : l≤𝓝 p) (Oo.eventually_mem pO)
  have hU : ∀ᶠ x in l,x∈U := self_mem_nhdsWithin
  have E : f=ᶠ[l]g := (hU.and hO).mono (fun _ h=>same h)
  have ft : Tendsto f l (𝓝 (f p)) := (fc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  have gt : Tendsto g l (𝓝 (g p)) := (gc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (ft.congr' E) gt

theorem actual_spin_local_original_normal_value_representatives_glue_uniquely_on_the_closed_physical_half_without_extending_the_field
    (U K : Set M) (Kc : K⊆closure U) (f : M→S)
    (rooms : ∀ p∈K,∃ (O : Set M) (g : M→S),IsOpen O ∧ p∈O ∧ ContinuousOn g O ∧ EqOn g f (U∩O)) :
    ∃ F : M→S,ContinuousOn F K ∧ EqOn F f (U∩K) ∧
      ∀ (O : Set M) (g : M→S),IsOpen O→ContinuousOn g O→EqOn g f (U∩O)→EqOn F g (K∩O) := by
  classical
  choose O g Oo mem gc equal using (fun p:K=>rooms p.val p.property)
  let F := fun x=>if h : x∈K then g ⟨x,h⟩ x else f x
  have locRead (V : Set M) (h : M→S) (Vo : IsOpen V) (hc : ContinuousOn h V) (read : EqOn h f (U∩V)) :
      EqOn F h (K∩V) := by
    rintro x ⟨xK,xV⟩
    let p : K := ⟨x,xK⟩
    have zz : x∈O p := mem p
    change (if k : x∈K then g ⟨x,k⟩ x else f x)=h x
    rw [dite_eq_left xK]
    apply actual_spin_two_continuous_native_scalar_representatives_of_the_same_original_open_side_have_the_same_value_at_each_true_boundary_point
      U (O p∩V) ((Oo p).inter Vo) x (Kc xK) ⟨zz,xV⟩ (g p) h
      ((gc p).mono inter_subset_left) (hc.mono inter_subset_right)
    intro a hA
    exact ((equal p) ⟨hA.1,hA.2.1⟩).trans ((read ⟨hA.1,hA.2.2⟩).symm)
  refine ⟨F,?_,?_,locRead⟩
  · intro x xK
    let p : K := ⟨x,xK⟩
    have v : EqOn F (g p) (K∩O p) := locRead (O p) (g p) (Oo p) (gc p) (equal p)
    have pO : x∈O p := mem p
    have point : F x=g p x := v ⟨xK,pO⟩
    have around : ∀ᶠ y in 𝓝[K] x,y∈O p :=
      (nhdsWithin_le_nhds : 𝓝[K] x≤𝓝 x) ((Oo p).eventually_mem pO)
    have hK : ∀ᶠ y in 𝓝[K] x,y∈K := self_mem_nhdsWithin
    have E : F=ᶠ[𝓝[K] x]g p :=
      (hK.and around).mono (fun _ h=>v h)
    change Tendsto F (𝓝[K] x) (𝓝 (F x))
    rw [point]
    have T : Tendsto (g p) (𝓝[K] x) (𝓝 (g p x)) :=
      ((gc p).continuousAt ((Oo p).mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
    exact T.congr' E.symm
  · rintro x ⟨xU,xK⟩
    let p : K := ⟨x,xK⟩
    have fx : F x=g p x := locRead (O p) (g p) (Oo p) (gc p) (equal p) ⟨xK,mem p⟩
    exact fx.trans ((equal p) ⟨xU,mem p⟩)

#print axioms actual_spin_two_continuous_native_scalar_representatives_of_the_same_original_open_side_have_the_same_value_at_each_true_boundary_point
#print axioms actual_spin_the_genuine_small_normal_product_reaches_its_original_face_from_strictly_inside_the_same_open_half
#print axioms actual_spin_local_original_normal_value_representatives_glue_uniquely_on_the_closed_physical_half_without_extending_the_field
end
end EMClassification.Tod3.SpinEnd
