import C30RSeatSpin.FlagInverse

/-! The geometric realization of the barycentric subdivision of a finite
downward-closed geometric marking is the same space. The map is the original
barycenter map on each flag, not an arbitrarily selected homeomorphism.
It preserves every old face exactly. The finite label set here contains all
potential faces; unused labels have identically zero weights. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Finset Set Function
open scoped BigOperators
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def flagFaces (K : Set (Finset J)) : Set (Finset (Finset J)) :=
  {T | T.Nonempty ∧ (∀t∈T,t∈K ∧ t.Nonempty) ∧ ∀t∈T,∀u∈T,t⊆u ∨ u⊆t}

def units (w:Finset J→ℝ) (t:Finset J) : ℝ := w t/(t.card:ℝ)
def flatten (w:Finset J→ℝ) : J→ℝ := heightRead (units w)

theorem sum_heightRead (c:Finset J→ℝ) :
    ∑i,heightRead c i=∑t,(t.card:ℝ)*c t := by
  classical
  unfold heightRead
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem maximal_flag_face {K:Set (Finset J)} {T:Finset (Finset J)} (h:T∈flagFaces K) :
    ∃ s∈T, ∀t∈T,t⊆s := by
  classical
  obtain ⟨s,hs,high⟩ := Finset.exists_max_image T Finset.card h.1
  refine ⟨s,hs,fun t ht=>?_⟩
  rcases h.2.2 t ht s hs with lt|gt
  · exact lt
  · exact (Finset.eq_of_subset_of_card_le gt (high t ht)) ▸ Finset.Subset.rfl

theorem units_mem {w:Finset J→ℝ} {K:Set (Finset J)} {T:Finset (Finset J)}
    (hT:T∈flagFaces K) (hw:w∈actualSpinClosedBarycentricSimplex T)
    {s:Finset J} (top:∀t∈T,t⊆s) :
    TopFace (units w) s ∧ (∀t,(t.card:ℝ)*units w t=w t) := by
  classical
  have supp (t:Finset J) (c:units w t≠0) : t∈T := by
    by_contra nt
    exact c (by simp [units,hw.2.2 t nt])
  refine ⟨⟨fun t=>div_nonneg (hw.1 t) (Nat.cast_nonneg _),?_,?_⟩,?_⟩
  · intro t ht
    exact ⟨(hT.2.1 t (supp t ht)).2,top t (supp t ht)⟩
  · intro t u ht hu
    exact hT.2.2 t (supp t ht) u (supp u hu)
  · intro t
    by_cases ht:t∈T
    · have hne:(t.card:ℝ)≠0:=by exact_mod_cast (Finset.card_pos.mpr (hT.2.1 t ht).2).ne'
      unfold units
      field_simp
    · simp [units,hw.2.2 t ht]

theorem flatten_maps {K : Set (Finset J)} {w:Finset J→ℝ}
    (h:w∈actualSpinBarycentricUnderlying (flagFaces K)) : flatten w∈actualSpinBarycentricUnderlying K := by
  obtain ⟨T,hT,hw⟩ := h
  obtain ⟨s,hs,top⟩ := maximal_flag_face hT
  obtain ⟨H,mass⟩ := units_mem hT hw top
  refine ⟨s,(hT.2.1 s hs).1,fun i=>height_nonneg _ H.1 i,?_,fun i=>height_outside H⟩
  unfold flatten
  rw [sum_heightRead]
  simpa only [mass] using hw.2.1

theorem flatten_injective {K:Set (Finset J)} :
    Set.InjOn (flatten (J:=J)) (actualSpinBarycentricUnderlying (flagFaces K)) := by
  intro v hv w hw same
  obtain ⟨Tv,hTv,hv⟩:=hv
  obtain ⟨Tw,hTw,hw⟩:=hw
  obtain ⟨Hv,mv⟩ := units_mem hTv hv (s:=Finset.univ) (fun t _=>Finset.subset_univ t)
  obtain ⟨Hw,mw⟩ := units_mem hTw hw (s:=Finset.univ) (fun t _=>Finset.subset_univ t)
  have U := heightRead_injective_on_nested_flags Finset.univ _ _ Hv Hw same
  funext t
  rw [←mv t,←mw t, U]

/-- Every point has an actual preimage at its own flags of subfaces in the same simplex. -/
theorem flatten_covers_face {K:Set (Finset J)}
    (down:∀s t:Finset J,t∈K→s⊆t→s.Nonempty→s∈K)
    {s:Finset J} (hs:s∈K) {x:J→ℝ} (hx:x∈actualSpinClosedBarycentricSimplex s) :
    ∃ w∈actualSpinBarycentricUnderlying (flagFaces K), flatten w = x ∧
      ∀ t, w t ≠ 0 → t⊆s := by
  classical
  let f := Finset.univ.filter (fun i=>0<x i)
  have hf (i:J):i∈f ↔ 0<x i:=by simp [f]
  have fs:f⊆s:=by
    intro i hi
    by_contra no
    exact ((hf i).1 hi).ne' (hx.2.2 i no)
  obtain ⟨c,cn,cs,chain,read⟩:=exists_nested_heights f x hx.1 hf
  let T:=Finset.univ.filter (fun t=>c t≠0)
  have hT (t:Finset J):t∈T ↔ c t≠0 := by simp [T]
  have mysum : (∑t,(t.card:ℝ)*c t)=1 := (sum_heightRead c).symm.trans (by rw [read,hx.2.1])
  have nonempty:T.Nonempty:=by
    by_contra h
    have all : ∀ t, c t=0 := fun t=>by by_contra nn; exact h ⟨t,(hT t).2 nn⟩
    simp [all] at mysum
  have valid : T∈flagFaces K := by
    refine ⟨nonempty,?_,fun t ht u hu=>chain t u ((hT t).1 ht) ((hT u).1 hu)⟩
    intro t ht
    have st:=cs t ((hT t).1 ht)
    exact ⟨down t s hs (st.2.trans fs) st.1,st.1⟩
  let w := fun t:Finset J=>(t.card:ℝ)*c t
  have unit : units w=c := by
    funext t
    by_cases ct:c t=0
    · simp [units,w,ct]
    · have card:(t.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr (cs t ct).1).ne'
      unfold units w
      field_simp
  refine ⟨w,⟨T,valid,fun t=>mul_nonneg (Nat.cast_nonneg _) (cn _),mysum,?_⟩,?_,?_⟩
  · intro t no
    have z : c t=0:=by by_contra nonz; exact no ((hT t).2 nonz)
    simp [w,z]
  · unfold flatten
    rw [unit,read]
  · intro t ht
    exact (cs t (fun c0=>ht (by simp [w,c0]))).2.trans fs

theorem continuous_flatten : Continuous (flatten (J:=J)) := by
  classical
  apply continuous_pi
  intro i
  unfold flatten heightRead units
  apply continuous_finsetSum
  intro t _
  by_cases it:i∈t
  · simpa [it] using (continuous_apply t : Continuous fun w:Finset J→ℝ=>w t).div_const (t.card:ℝ)
  · simpa [it] using (continuous_const : Continuous (fun _ : Finset J → ℝ => (0:ℝ)))

theorem compact_simplex (s:Finset J) : IsCompact (actualSpinClosedBarycentricSimplex s) := by
  have closed : IsClosed (actualSpinClosedBarycentricSimplex s) := by
    let W:Set (J→ℝ):={x|(∑i,x i)=1}
    have hw:IsClosed W := isClosed_eq (continuous_finsetSum _ (fun i _=>continuous_apply i)) continuous_const
    have e:actualSpinClosedBarycentricSimplex s =
      (⋂i:J,{x:J→ℝ|0≤x i}) ∩ (W ∩ ⋂i:{i:J//i∉s},{x:J→ℝ|x i.val=0}) := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
      exact ⟨fun z=>⟨z.1,z.2.1,fun i=>z.2.2 i.val i.property⟩,
        fun z=>⟨z.1,z.2.1,fun i no=>z.2.2 ⟨i,no⟩⟩⟩
    rw [e]
    exact (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_apply i))).inter
      (hw.inter (isClosed_iInter (fun i=>isClosed_eq (continuous_apply i.val) continuous_const)))
  refine (isCompact_pi_infinite (fun _ : J=>isCompact_Icc (a:=0) (b:=(1:ℝ)))).of_isClosed_subset closed ?_
  intro x hx
  intro i
  refine ⟨hx.1 i,?_⟩
  rw [←hx.2.1]
  exact Finset.single_le_sum (f:=x) (fun t _=>hx.1 t) (Finset.mem_univ i)

theorem compact_underlying (K:Set (Finset J)) : IsCompact (actualSpinBarycentricUnderlying K) := by
  have e:actualSpinBarycentricUnderlying K=⋃s:K,actualSpinClosedBarycentricSimplex s.val := by
    ext x
    exact ⟨fun ⟨s,hs,hx⟩=>Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩,
      fun h=> by obtain ⟨s,hs⟩:=Set.mem_iUnion.mp h;exact ⟨s.val,s.property,hs⟩⟩
  rw [e]
  exact isCompact_iUnion (fun s=>compact_simplex s.val)

/-- Genuine geometric barycentric subdivision homeomorphism. -/
def subdivisionHomeomorph (K:Set (Finset J))
    (down:∀s t:Finset J,t∈K→s⊆t→s.Nonempty→s∈K) :
    actualSpinBarycentricUnderlying (flagFaces K) ≃ₜ actualSpinBarycentricUnderlying K := by
  let f : actualSpinBarycentricUnderlying (flagFaces K) → actualSpinBarycentricUnderlying K :=
    fun w=>⟨flatten w.val,flatten_maps w.property⟩
  have fc : Continuous f := (continuous_flatten.comp continuous_subtype_val).subtype_mk _
  have fi : Injective f := fun x y h=>Subtype.ext (flatten_injective x.property y.property (congrArg Subtype.val h))
  have fs : Surjective f := by
    intro x
    obtain ⟨s,hs,hx⟩:=x.property
    obtain ⟨w,hw,eq,_⟩:=flatten_covers_face down hs hx
    exact ⟨⟨w,hw⟩,Subtype.ext eq⟩
  letI : CompactSpace (actualSpinBarycentricUnderlying (flagFaces K)) :=
    isCompact_iff_compactSpace.mp (compact_underlying _)
  exact Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨fi,fs⟩) fc

theorem subdivisionHomeomorph_apply (K:Set (Finset J)) (down)
    (w:actualSpinBarycentricUnderlying (flagFaces K)) :
    (subdivisionHomeomorph K down w).val=flatten w.val := rfl

/-- Boundary preservation is an equality on the original points of each old face. -/
theorem subdivision_preserves_closed_face {K:Set (Finset J)} (down)
    (w:actualSpinBarycentricUnderlying (flagFaces K)) (s:Finset J) :
    (subdivisionHomeomorph K down w).val ∈ actualSpinClosedBarycentricSimplex s ↔
      ∀ t, w.val t≠0 → t⊆s := by
  classical
  obtain ⟨T,hT,hw⟩ := w.property
  obtain ⟨top,ht,largest⟩ := maximal_flag_face hT
  obtain ⟨H,mass⟩:=units_mem hT hw largest
  rw [subdivisionHomeomorph_apply]
  constructor
  · intro old t wt i it
    have ct : units w.val t ≠ 0 := fun z=>wt (by rw [←mass t,z,mul_zero])
    have pos : 0<flatten w.val i := (lt_of_le_of_ne (H.1 t) ct.symm).trans_le (height_le _ H.1 it)
    by_contra no
    exact pos.ne' (old.2.2 i no)
  · intro inside
    have total : (∑i,flatten w.val i)=1 := by
      unfold flatten
      rw [sum_heightRead]
      simpa only [mass] using hw.2.1
    refine ⟨fun i=>height_nonneg _ H.1 i,total,?_⟩
    apply height_outside
    refine ⟨H.1,?_,H.2.2⟩
    intro t ct
    exact ⟨(H.2.1 t ct).1,inside t (fun wt=>ct (by simp [units,wt]))⟩

#print axioms subdivisionHomeomorph
#print axioms subdivision_preserves_closed_face
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin