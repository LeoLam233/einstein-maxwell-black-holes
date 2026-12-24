import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_TOPOLOGY_R6

/-! A global scalar radius on the actual attached model. In the
nonpositive region every point retains its one physical root
collar tag. Its pieces are clopen relatively, so a pre-exit
connected segment cannot switch from an ingoing to outgoing collar. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
noncomputable section
set_option autoImplicit false
variable {X I:Type*} {C:I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]

def gluedOriginalScalar (e:∀i,OpenPartialHomeomorph (C i) X)
    (f:X→ℝ) (g:∀i,C i→ℝ) : Space e→ℝ :=
  Sum.elim f (fun c=>g c.1 c.2.val)

theorem glued_original_scalar_reads_actual_collar
    (e:∀i,OpenPartialHomeomorph (C i) X) (f:X→ℝ) (g:∀i,C i→ℝ)
    (agrees:∀i x,x∈(e i).source→f (e i x)=g i x)
    (i:I) (x:C i) :
    gluedOriginalScalar e f g (collarIncl e i x)=g i x := by
  by_cases h:x∈(e i).source
  · rw [collarIncl_agrees e i x h]
    exact agrees i x h
  · rw [collarIncl_beyond e i x h]
    rfl

theorem glued_original_scalar_continuous
    (e:∀i,OpenPartialHomeomorph (C i) X) (f:X→ℝ) (g:∀i,C i→ℝ)
    (fc:Continuous f) (gc:∀i,Continuous (g i))
    (agrees:∀i x,x∈(e i).source→f (e i x)=g i x) :
    Continuous (gluedOriginalScalar e f g) := by
  apply continuous_def.2
  intro U hU
  apply (collarGluing_isOpen_iff e _).2
  constructor
  · exact fc.isOpen_preimage U hU
  · intro i
    have E : (fun x=>gluedOriginalScalar e f g (collarIncl e i x))=g i :=
      funext (glued_original_scalar_reads_actual_collar e f g agrees i)
    change IsOpen ((fun x=>gluedOriginalScalar e f g (collarIncl e i x)) ⁻¹' U)
    rw [E]
    exact (gc i).isOpen_preimage U hU

theorem glued_original_positive_scalar_exactly_exterior
    (e:∀i,OpenPartialHomeomorph (C i) X) (f:X→ℝ) (g:∀i,C i→ℝ)
    (positive:∀ x,0<f x) (only_source:∀i x,0<g i x→x∈(e i).source) :
    {x:Space e|0<gluedOriginalScalar e f g x}=range (exteriorIncl e) := by
  ext x
  rcases x with x|⟨i,⟨x,out⟩⟩
  · constructor
    · intro _
      exact ⟨x,rfl⟩
    · intro _
      exact positive x
  · constructor
    · intro p
      exact (out (only_source i x p)).elim
    · rintro ⟨z,eq⟩
      change Sum.inl z=Sum.inr (⟨i,⟨x,out⟩⟩ : Σ k, {y:C k // y∉(e k).source}) at eq
      cases eq

theorem glued_original_nonpositive_collars_pairwise_disjoint
    (e:∀i,OpenPartialHomeomorph (C i) X) (f:X→ℝ) (g:∀i,C i→ℝ)
    (positive:∀ x,0<f x)
    {i j:I} (different:i≠j) :
    Disjoint (range (collarIncl e i) ∩ {x|gluedOriginalScalar e f g x≤0})
      (range (collarIncl e j) ∩ {x|gluedOriginalScalar e f g x≤0}) := by
  apply Set.disjoint_left.2
  rintro x ⟨⟨u,hu⟩,xr⟩ ⟨⟨v,hv⟩,_⟩
  change gluedOriginalScalar e f g x≤0 at xr
  have hU:u∉(e i).source := fun h=>by
    rw [collarIncl_agrees e i u h] at hu
    exact (not_lt_of_ge xr) (by rw [←hu];exact positive (e i u))
  have hV:v∉(e j).source := fun h=>by
    rw [collarIncl_agrees e j v h] at hv
    exact (not_lt_of_ge xr) (by rw [←hv];exact positive (e j v))
  have eq := hu.trans hv.symm
  rw [collarIncl_beyond e i u hU,collarIncl_beyond e j v hV] at eq
  exact different (congrArg Sigma.fst (Sum.inr.inj eq))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.glued_original_scalar_reads_actual_collar
#print axioms EMClassification.ConverseGlue.glued_original_scalar_continuous
#print axioms EMClassification.ConverseGlue.glued_original_positive_scalar_exactly_exterior
#print axioms EMClassification.ConverseGlue.glued_original_nonpositive_collars_pairwise_disjoint
