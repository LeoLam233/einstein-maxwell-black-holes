import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_DOUBLE_R3
import MODEL_FOUNDATION_R3

/-! A signed collar chart of the exact filled double. Its unsigned
chart on each original copy is the given terminal collar. The
point and angular label are retained; the only new operation is
the sign of the genuine normal defining coordinate. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

variable {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]

def actualFillingAbsCollarCoord (y : ℝ×Z) : Set.Ici (0:ℝ)×Z :=
  (⟨|y.1|,Set.mem_Ici.mpr (abs_nonneg y.1)⟩,y.2)

theorem actualFilling_absCollarCoord_continuous :
    Continuous (actualFillingAbsCollarCoord : ℝ×Z→Set.Ici (0:ℝ)×Z) :=
  (continuous_fst.abs.subtype_mk _).prodMk continuous_snd

omit [TopologicalSpace B] in theorem actualFillingDouble_abs_coordinate (d : B→ℝ) (d₀ : ∀ x,0≤d x)
    (z : ActualFillingDouble d) : |z.val.1|=d z.val.2 := by
  obtain ⟨⟨s,x⟩,E⟩ := z.property
  have z₁ := congrArg Prod.fst E
  have z₂ := congrArg Prod.snd E
  change x=z.val.2 at z₂
  rw [←z₂,←z₁]
  cases s <;> simp [actualFillingDoubleCopies,abs_of_nonneg (d₀ x)]

def actualFillingDouble_signed_collar
    (d : B→ℝ) (d₀ : ∀ x,0≤d x)
    (e : OpenPartialHomeomorph B (Set.Ici (0:ℝ)×Z))
    (r : ∀ x∈e.source,(e x).1.val=d x) :
    OpenPartialHomeomorph (ActualFillingDouble d) (ℝ×Z) := by
  let U : Set (ActualFillingDouble d) := {x|x.val.2∈e.source}
  let V := actualFillingAbsCollarCoord ⁻¹' e.target
  let F := fun x : ActualFillingDouble d=>(x.val.1,(e x.val.2).2)
  let P := fun y : ℝ×Z=>e.symm (actualFillingAbsCollarCoord y)
  let G := fun y : ℝ×Z=>actualFillingDoubleIncl d (decide (0≤y.1)) (P y)
  have pU (y : ℝ×Z) (hy : y∈V) : P y∈e.source := e.map_target hy
  have pA (y : ℝ×Z) (hy : y∈V) : e (P y)=actualFillingAbsCollarCoord y := e.right_inv hy
  have FR (x : ActualFillingDouble d) (hx : x∈U) : actualFillingAbsCollarCoord (F x)=e x.val.2 := by
    apply Prod.ext
    · apply Subtype.ext
      exact (actualFillingDouble_abs_coordinate d d₀ x).trans (r _ hx).symm
    · rfl
  have FE (x : ActualFillingDouble d) (hx : x∈U) : F x∈V := by
    change actualFillingAbsCollarCoord (F x)∈e.target
    rw [FR x hx]
    exact e.map_source hx
  have G1 (y : ℝ×Z) (hy : y∈V) : (G y).val.1=y.1 := by
    have z := congrArg (fun q : Set.Ici (0:ℝ)×Z=>q.1.val) (pA y hy)
    change (e (P y)).1.val=|y.1| at z
    rw [r _ (pU y hy)] at z
    change (if decide (0≤y.1) then d (P y) else -d (P y))=y.1
    by_cases H : 0≤y.1
    · simp only [H,decide_true,ite_true,z,abs_of_nonneg H]
    · simp [H,z,abs_of_neg (lt_of_not_ge H)]
  have LR (x : ActualFillingDouble d) (hx : x∈U) : G (F x)=x := by
    apply Subtype.ext
    apply Prod.ext
    · exact G1 (F x) (FE x hx)
    · change e.symm (actualFillingAbsCollarCoord (F x))=x.val.2
      rw [FR x hx,e.left_inv hx]
  have RL (y : ℝ×Z) (hy : y∈V) : F (G y)=y := by
    apply Prod.ext
    · exact G1 y hy
    · change (e (P y)).2=y.2
      exact congrArg Prod.snd (pA y hy)
  have pc : ContinuousOn P V :=
    e.continuousOn_symm.comp actualFilling_absCollarCoord_continuous.continuousOn (fun _ h=>h)
  refine
    { toPartialEquiv :=
        { toFun:=F, invFun:=G, source:=U, target:=V, map_source':=FE, map_target':=pU,
          left_inv':=LR, right_inv':=RL }
      open_source:=e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
      open_target:=e.open_target.preimage actualFilling_absCollarCoord_continuous
      continuousOn_toFun:=?_
      continuousOn_invFun:=?_ }
  · exact (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
      (continuous_snd.comp_continuousOn (e.continuousOn.comp
        (continuous_snd.comp continuous_subtype_val).continuousOn (fun _ h=>h)))
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have C : Continuous (fun y : V=>(y.val.1,P y.val)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk (continuousOn_iff_continuous_domRestrict.mp pc)
    have E : (fun y : V=>(G y.val).val)=fun y : V=>(y.val.1,P y.val) := by
      funext y
      exact Prod.ext (G1 y.val y.property) rfl
    have Cv : Continuous (fun y : V=>(G y.val).val) := by rw [E]; exact C
    exact Cv.subtype_mk (fun y=>(G y.val).property)

theorem actualFillingDouble_signed_collar_reflection
    (d : B→ℝ) (d₀ : ∀ x,0≤d x) (e : OpenPartialHomeomorph B (Set.Ici (0:ℝ)×Z))
    (r : ∀ x∈e.source,(e x).1.val=d x) (x : ActualFillingDouble d) :
    let W := actualFillingDouble_signed_collar d d₀ e r
    W (actualFillingDoubleReflect d x)=(-(W x).1,(W x).2) := by
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingDouble_signed_collar
#print axioms EMClassification.Tod4.actualFillingDouble_signed_collar_reflection
