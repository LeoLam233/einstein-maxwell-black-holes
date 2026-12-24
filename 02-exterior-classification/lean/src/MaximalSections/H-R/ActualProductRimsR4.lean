import C30RTod5WholePhysicalTruncationR3
import C30RTod5SameAmbientClosedDoubleR3

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff Manifold
noncomputable section

variable {Q I E : Type*} [TopologicalSpace Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] {J : I→Type*}

def c30rTod5PhysicalRimChart
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (p : I→OpenPartialHomeomorph ℝ ℝ)
    (a : ∀ i,J i→OpenPartialHomeomorph (Y i) E)
    (j : Σ i,J i) : OpenPartialHomeomorph Q (ℝ×E) :=
  (e j.1).trans ((p j.1).prod (a j.1 j.2))

set_option maxHeartbeats 0 in
/-- The core and all finite chart rooms are taken from the same
actual product ends and the same actual radial cut. The radial
relabeling is local (the affine-in-physical-radius chart need
not extend to a bijection of all real logarithmic depths). All
angular changes at a terminal rim are read from its own sphere;
there are no transitions between different terminal labels. -/
def c30rTod5TheRealProductEndAtlasPaysTheWholeAmbientCutAtlas
    [Finite I] (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (b c : I→ℝ) (bc : ∀ i,b i<c i)
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (closed : ∀ i,IsClosed {x:Q|x∈(e i).source∧b i≤(e i x).1})
    (d : Q→ℝ) (d₀ : ∀ x,0≤d x)
    (φ : I→ℝ→ℝ) (φA : ∀ i,StrictAnti (φ i)) (φ₀ : ∀ i,φ i (c i)=0)
    (exactGap : ∀ i x,x∈(e i).source→φ i ((e i x).1)∈Icc (0:ℝ) 1→d x=φ i ((e i x).1))
    (p : I→OpenPartialHomeomorph ℝ ℝ)
    (pc : ∀ i,c i∈(p i).source)
    (pr : ∀ i u,u∈(p i).source→(p i) u=φ i u ∧ φ i u≤1)
    (a : ∀ i,J i→OpenPartialHomeomorph (Y i) E)
    (aCov : ∀ i y,∃ k,y∈(a i k).source)
    (aDiff : ∀ i (j k : J i),ContDiffOn ℝ ∞ ((a i k)∘(a i j).symm)
      {z|z∈(a i j).target∧(a i j).symm z∈(a i k).source})
    (f : Q→OpenPartialHomeomorph Q (ℝ×E)) (fc : ∀ x,x∈(f x).source)
    (D : let g : (Q⊕(Σ i,J i))→OpenPartialHomeomorph Q (ℝ×E) :=
       fun j=>j.elim f (c30rTod5PhysicalRimChart e p a)
       ∀ i k,ContDiffOn ℝ ∞ ((g k)∘(g i).symm)
          {z|z∈(g i).target ∧ (g i).symm z∈(g k).source}) :
    let K : Set Q := (⋃ i,{x:Q|x∈(e i).source∧c i<(e i x).1})ᶜ
    (∀ x∈K,d x=0 ↔ ∃ i,x∈(e i).source∧(e i x).1=c i) →
    C30RTod5ActualAmbientCutAtlas (E:=E) (I:=Q) (J:=Σ i,J i) K d := by
  classical
  intro K zero
  let g : (Q⊕(Σ i,J i))→OpenPartialHomeomorph Q (ℝ×E) :=
    fun j=>j.elim f (c30rTod5PhysicalRimChart e p a)
  have tr (i : I) (x : Q) (X : x∈(e i).source) :
      x∈K ↔ (e i x).1≤c i := by
    constructor
    · intro k
      exact le_of_not_gt (fun l=>k (mem_iUnion.mpr ⟨i,X,l⟩))
    · intro l q
      obtain ⟨j,Y,u⟩ := mem_iUnion.mp q
      by_cases s : i=j
      · subst j
        exact (not_lt_of_ge l) u
      · exact Set.disjoint_left.mp (sep s) X Y
  let B (i : I) : Set Q := {x:Q|x∈(e i).source∧b i≤(e i x).1}
  let C (i : I) : Set Q := {x:Q|x∈(e i).source∧c i≤(e i x).1}
  have ceq (i : I) : C i=B i ∩ (fun x=>(e i x).1) ⁻¹' Ici (c i) := by
    ext x
    exact ⟨fun X=>⟨⟨X.1,(bc i).le.trans X.2⟩,X.2⟩,fun X=>⟨X.1.1,X.2⟩⟩
  have Cl (i : I) : IsClosed (C i) := by
    have W : IsOpen (C i)ᶜ := by
      apply isOpen_iff_mem_nhds.mpr
      intro x X
      by_cases H : x∈B i
      · have xE : x∈(e i).source := H.1
        have xR : (e i x).1<c i := lt_of_not_ge (fun L=>X ⟨xE,L⟩)
        have E := ((e i).continuousOn.fst.continuousAt ((e i).open_source.mem_nhds xE))
        exact (E.tendsto.eventually_lt_const xR).mono (fun _ L U=>not_lt_of_ge U.2 L)
      · exact ((closed i).isOpen_compl.eventually_mem H).mono
          (fun _ L U=>L ⟨U.1,(bc i).le.trans U.2⟩)
    simpa only [compl_compl] using W.isClosed_compl
  have inp : {x:Q|x∈K∧0<d x}=(⋃ i,C i)ᶜ := by
    ext x
    constructor
    · intro X W
      obtain ⟨i,U,L⟩ := mem_iUnion.mp W
      have q := le_antisymm ((tr i x U).1 X.1) L
      exact (ne_of_gt X.2) ((zero x X.1).2 ⟨i,U,q⟩)
    · intro X
      have Kx : x∈K := fun W=>by
        obtain ⟨i,U,L⟩ := mem_iUnion.mp W
        exact X (mem_iUnion.mpr ⟨i,U,L.le⟩)
      refine ⟨Kx,lt_of_le_of_ne (d₀ x) (Ne.symm ?_)⟩
      intro z
      obtain ⟨i,U,eq⟩ := (zero x Kx).1 z
      exact X (mem_iUnion.mpr ⟨i,U,eq.ge⟩)
  have src (j : Σ i,J i) (x : Q) :
      x∈(g (.inr j)).source ↔ x∈(e j.1).source ∧
        (e j.1 x).1∈(p j.1).source ∧ (e j.1 x).2∈(a j.1 j.2).source := Iff.rfl
  have read (j : Σ i,J i) (x : Q) :
      g (.inr j) x=((p j.1) (e j.1 x).1,(a j.1 j.2) (e j.1 x).2) := rfl
  have pos (j : Σ i,J i) (x : Q) (X : x∈(g (.inr j)).source) :
      x∈K↔0≤(g (.inr j) x).1 := by
    obtain ⟨S,P,_⟩ := (src j x).1 X
    rw [read,(pr j.1 _ P).1,tr j.1 x S,←φ₀ j.1]
    exact (φA j.1).le_iff_ge.symm
  refine
    { chart := g
      interior := ?_
      coreCover := fun x _ _=>⟨x,fc x⟩
      rimCover := ?_
      rimCut := pos
      rimValue := ?_
      smooth := D
      angles := ?_ }
  · rw [inp]
    exact (isClosed_iUnion_of_finite Cl).isOpen_compl
  · intro x X H
    obtain ⟨i,S,L⟩ := (zero x X).1 H
    obtain ⟨k,hk⟩ := aCov i (e i x).2
    refine ⟨⟨i,k⟩,(src ⟨i,k⟩ x).2 ⟨S,?_,hk⟩⟩
    rw [L]
    exact pc i
  · intro j x X U
    obtain ⟨S,P,_⟩ := (src j x).1 U
    have Q : (p j.1) (e j.1 x).1=φ j.1 (e j.1 x).1 := (pr j.1 _ P).1
    have R : 0≤(p j.1) (e j.1 x).1 := (pos j x U).1 X
    rw [read,Q]
    exact exactGap j.1 x S ⟨Q ▸ R,(pr j.1 _ P).2⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k
    · subst k
      let U := {z|z∈(a i j).target∧(a i j).symm z∈(a i l).source}
      refine ⟨(a i l)∘(a i j).symm,U,aDiff i j l,?_⟩
      intro x X
      have L := ((src ⟨i,j⟩ x).1 X.1).2.2
      have R := ((src ⟨i,l⟩ x).1 X.2).2.2
      rw [read,read]
      change (a i j) (e i x).2∈U ∧
        (a i l) (e i x).2=(a i l) ((a i j).symm ((a i j) (e i x).2))
      rw [(a i j).left_inv L]
      exact ⟨⟨(a i j).map_source L,by rw [(a i j).left_inv L]; exact R⟩,rfl⟩
    · refine ⟨id,univ,contDiff_id.contDiffOn,?_⟩
      intro x X
      exact False.elim (Set.disjoint_left.mp (sep h) ((src ⟨i,j⟩ x).1 X.1).1
        ((src ⟨k,l⟩ x).1 X.2).1)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5TheRealProductEndAtlasPaysTheWholeAmbientCutAtlas
