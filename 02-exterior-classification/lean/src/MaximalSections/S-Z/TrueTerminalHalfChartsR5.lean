import TOD4_GRAPH_ACTUAL_DOUBLE_SIGNED_COLLAR_R6

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology
noncomputable section

/-- The true truncated original side inherits its half-room by
restricting the actual ambient radial/angle chart. Doubling acts
only on the signed value of the same physical defining radius;
the physical angular label and inverse are literally unchanged. -/
theorem c30rTod5_the_actual_physical_cut_has_its_own_half_chart_and_its_same_signed_double_chart
    {Q Z : Type*} [TopologicalSpace Q] [TopologicalSpace Z] (K : Set Q) (x₀ : K)
    (e : OpenPartialHomeomorph Q (ℝ×Z)) (d : K→ℝ) (d₀ : ∀ x,0≤d x)
    (cut : ∀ x∈e.source,x∈K↔0≤(e x).1)
    (read : ∀ x : K,x.val∈e.source→d x=(e x.val).1) :
    ∃ C : OpenPartialHomeomorph K (Ici (0:ℝ)×Z),
      let V := fun z : Ici (0:ℝ)×Z=>(z.1.val,z.2)
      C.source=Subtype.val ⁻¹' e.source ∧ C.target=V ⁻¹' e.target ∧
      (∀ x∈C.source,V (C x)=e x.val) ∧
      (∀ z∈C.target,(C.symm z).val=e.symm (V z)) ∧
      ∃ W : OpenPartialHomeomorph (ActualFillingDouble d) (ℝ×Z),
        (∀ s x,x.val∈e.source→actualFillingDoubleIncl d s x∈W.source ∧
          W (actualFillingDoubleIncl d s x)=(if s then d x else -d x,(e x.val).2)) ∧
        (∀ z,W (actualFillingDoubleReflect d z)=(-(W z).1,(W z).2)) := by
  classical
  let V := fun z : Ici (0:ℝ)×Z=>(z.1.val,z.2)
  have vc : Continuous V := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let U : Set K := Subtype.val ⁻¹' e.source
  let J := V ⁻¹' e.target
  let f (x : K) : Ici (0:ℝ)×Z :=
    (⟨max 0 (e x.val).1,show 0 ≤ max (0:ℝ) (e x.val).1 from le_max_left _ _⟩,(e x.val).2)
  let q (z : Ici (0:ℝ)×Z) := e.symm (V z)
  have qs (z : Ici (0:ℝ)×Z) (Z : z∈J) : q z∈e.source := e.map_target Z
  have qr (z : Ici (0:ℝ)×Z) (Z : z∈J) : e (q z)=V z := e.right_inv Z
  have qk (z : Ici (0:ℝ)×Z) (Z : z∈J) : q z∈K := by
    apply (cut _ (qs z Z)).2
    rw [qr z Z]
    exact z.1.property
  let g (z : Ici (0:ℝ)×Z) : K := if h : q z∈K then ⟨q z,h⟩ else x₀
  have gval (z : Ici (0:ℝ)×Z) (Z : z∈J) : (g z).val=q z := by simp only [g,dite_eq_left (qk z Z)]
  have fv (x : K) (X : x∈U) : V (f x)=e x.val := by
    have h : 0≤(e x.val).1 := (cut _ X).1 x.property
    exact Prod.ext (max_eq_right h) rfl
  have fs (x : K) (X : x∈U) : f x∈J := by
    change V (f x)∈e.target
    rw [fv x X]
    exact e.map_source X
  have gs (z : Ici (0:ℝ)×Z) (Z : z∈J) : g z∈U := by
    change (g z).val∈e.source
    rw [gval z Z]
    exact qs z Z
  have fg (z : Ici (0:ℝ)×Z) (Hz : z∈J) : f (g z)=z := by
    have h : Function.Injective V := by
      intro a b h
      have p : a.1.val=b.1.val := congrArg (fun q : ℝ×Z=>q.1) h
      have q : a.2=b.2 := congrArg (fun q : ℝ×Z=>q.2) h
      exact Prod.ext (Subtype.ext p) q
    apply h
    rw [fv _ (gs z Hz),gval z Hz,qr z Hz]
  have gf (x : K) (X : x∈U) : g (f x)=x := by
    apply Subtype.ext
    rw [gval _ (fs x X)]
    change e.symm (V (f x))=x.val
    rw [fv x X,e.left_inv X]
  have c : ContinuousOn (fun x : K=>e x.val) U :=
    e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ X=>X)
  have fc : ContinuousOn f U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have A : Continuous (fun x : U=>e x.val.val) := continuousOn_iff_continuous_domRestrict.mp c
    exact ((continuous_const.max A.fst).subtype_mk (fun _=>le_max_left _ _)).prodMk A.snd
  have qc : ContinuousOn q J := e.continuousOn_symm.comp vc.continuousOn (fun _ Z=>Z)
  have gc : ContinuousOn g J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have A : Continuous (fun z : J=>q z.val) := continuousOn_iff_continuous_domRestrict.mp qc
    have B : Continuous (fun z : J=>(g z.val).val) := by
      have E : (fun z : J=>(g z.val).val)=fun z : J=>q z.val :=
        funext (fun z=>gval z.val z.property)
      rw [E]
      exact A
    exact B.subtype_mk (fun z=>(g z.val).property)
  let C : OpenPartialHomeomorph K (Ici (0:ℝ)×Z) :=
    { toPartialEquiv :=
        { toFun:=f,invFun:=g,source:=U,target:=J,map_source':=fs,map_target':=gs,
          left_inv':=gf,right_inv':=fg }
      open_source:=e.open_source.preimage continuous_subtype_val
      open_target:=e.open_target.preimage vc
      continuousOn_toFun:=fc
      continuousOn_invFun:=gc }
  have D (x : K) (X : x∈C.source) : (C x).1.val=d x := by
    have F := congrArg Prod.fst (fv x X)
    exact F.trans (read x X).symm
  let W := actualFillingDouble_signed_collar d d₀ C D
  refine ⟨C,rfl,rfl,fv,gval,W,?_,actualFillingDouble_signed_collar_reflection d d₀ C D⟩
  intro s x X
  exact ⟨X,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_physical_cut_has_its_own_half_chart_and_its_same_signed_double_chart
