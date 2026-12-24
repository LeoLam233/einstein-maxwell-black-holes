import integration_tod3.SpinActualTruncatedCoreSimplyConnected
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.ZMod.Basic

/-! The degree-one cohomological input for the C30R compact physical pair,
on the ordinary singular simplices of its actual carrier. The two halves
of a path homotopy are tested as actual standard two-simplices; no good
cover, triangulation of the physical carrier, or duality is used here. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Convexity unitInterval
noncomputable section
set_option autoImplicit false

abbrev SingularSegment := StdSimplex ℝ (Fin 2)
abbrev SingularTriangle := StdSimplex ℝ (Fin 3)

private def segmentParameter (s : SingularSegment) : I :=
  ⟨s.weights 1, s.weights_nonneg 1, s.weights_apply_le_one 1⟩

private def simplexLine (t : I) : SingularSegment :=
  StdSimplex.duple (0 : Fin 2) 1 (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

private theorem parameter_line (t : I) : segmentParameter (simplexLine t) = t := by
  apply Subtype.ext
  simp [segmentParameter, simplexLine, StdSimplex.duple, Finsupp.single_apply]

private theorem line_parameter (s : SingularSegment) : simplexLine (segmentParameter s) = s := by
  apply StdSimplex.ext
  ext i
  fin_cases i
  · have hz : 1 - s.weights 1 = s.weights 0 := by linarith only [s.total_fin_two]
    simpa [simplexLine, segmentParameter, StdSimplex.duple] using hz
  · simp [segmentParameter, simplexLine, StdSimplex.duple, Finsupp.single_apply]

private theorem simplexLine_continuous : Continuous simplexLine := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · have H : Continuous (fun t : I => 1 - (t : ℝ)) := by fun_prop
    simpa [Function.comp_apply, simplexLine, StdSimplex.duple] using H
  · simpa [Function.comp_apply, simplexLine, StdSimplex.duple, Finsupp.single_apply] using
      (continuous_subtype_val : Continuous (fun t : I => (t : ℝ)))

/-- The standard face omitting vertex `j`, without changing the ambient singular simplex. -/
def singularTriangleFace (j : Fin 3) : C(SingularSegment, SingularTriangle) :=
  ⟨StdSimplex.map j.succAbove, StdSimplex.continuous_map ℝ j.succAbove⟩

private def lower (s : SingularTriangle) : I :=
  ⟨s.weights 2, s.weights_nonneg 2, s.weights_apply_le_one 2⟩

private def upper (s : SingularTriangle) : I :=
  ⟨1 - s.weights 0, sub_nonneg.mpr (s.weights_apply_le_one 0),
    sub_le_self 1 (s.weights_nonneg 0)⟩

private theorem lower_continuous : Continuous lower :=
  (StdSimplex.continuous_weights_apply ℝ (2 : Fin 3)).subtype_mk _

private theorem upper_continuous : Continuous upper :=
  (continuous_const.sub (StdSimplex.continuous_weights_apply ℝ (0 : Fin 3))).subtype_mk _

private theorem lower_face (s : SingularSegment) :
    lower (singularTriangleFace 2 s) = 0 ∧
    lower (singularTriangleFace 0 s) = segmentParameter s ∧
    lower (singularTriangleFace 1 s) = segmentParameter s := by
  rw [← line_parameter s]
  have f00 : (0 : Fin 3).succAbove (0 : Fin 2) = (1 : Fin 3) := by decide
  have f01 : (0 : Fin 3).succAbove (1 : Fin 2) = (2 : Fin 3) := by decide
  have f10 : (1 : Fin 3).succAbove (0 : Fin 2) = (0 : Fin 3) := by decide
  have f11 : (1 : Fin 3).succAbove (1 : Fin 2) = (2 : Fin 3) := by decide
  have f20 : (2 : Fin 3).succAbove (0 : Fin 2) = (0 : Fin 3) := by decide
  have f21 : (2 : Fin 3).succAbove (1 : Fin 2) = (1 : Fin 3) := by decide
  rw [parameter_line]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp only [lower, singularTriangleFace, ContinuousMap.coe_mk, simplexLine,
      StdSimplex.map_duple, f00, f01, f10, f11, f20, f21, Subtype.coe_mk] <;>
    simp [StdSimplex.duple, Finsupp.single_apply]

private theorem upper_face (s : SingularSegment) :
    upper (singularTriangleFace 2 s) = segmentParameter s ∧
    upper (singularTriangleFace 0 s) = 1 ∧
    upper (singularTriangleFace 1 s) = segmentParameter s := by
  rw [← line_parameter s]
  have f00 : (0 : Fin 3).succAbove (0 : Fin 2) = (1 : Fin 3) := by decide
  have f01 : (0 : Fin 3).succAbove (1 : Fin 2) = (2 : Fin 3) := by decide
  have f10 : (1 : Fin 3).succAbove (0 : Fin 2) = (0 : Fin 3) := by decide
  have f11 : (1 : Fin 3).succAbove (1 : Fin 2) = (2 : Fin 3) := by decide
  have f20 : (2 : Fin 3).succAbove (0 : Fin 2) = (0 : Fin 3) := by decide
  have f21 : (2 : Fin 3).succAbove (1 : Fin 2) = (1 : Fin 3) := by decide
  rw [parameter_line]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp only [upper, singularTriangleFace, ContinuousMap.coe_mk, simplexLine,
      StdSimplex.map_duple, f00, f01, f10, f11, f20, f21, Subtype.coe_mk] <;>
    simp [StdSimplex.duple, Finsupp.single_apply]

variable {X : Type*} [TopologicalSpace X]

/-- Vanishing on the ordinary mod-two boundary of every singular triangle. -/
def IsSingularModTwoOneCocycle (a : C(SingularSegment, X) → ZMod 2) : Prop :=
  ∀ z : C(SingularTriangle, X),
    a (z.comp (singularTriangleFace 2)) + a (z.comp (singularTriangleFace 0)) =
      a (z.comp (singularTriangleFace 1))

private def segmentOfPath {x y : X} (p : Path x y) : C(SingularSegment, X) :=
  p.toContinuousMap.comp ⟨segmentParameter, (StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).subtype_mk _⟩

private theorem path_constant_charge
    (a : C(SingularSegment, X) → ZMod 2) (h : IsSingularModTwoOneCocycle a) (x : X) :
    a (segmentOfPath (Path.refl x)) = 0 := by
  have c : segmentOfPath (Path.refl x) = ContinuousMap.const _ x := by ext; rfl
  rw [c]
  have eq := h (ContinuousMap.const SingularTriangle x)
  simp only [ContinuousMap.const_comp] at eq
  exact add_right_cancel (eq.trans (zero_add _).symm)

private theorem singular_homotopic_same_charge
    (a : C(SingularSegment, X) → ZMod 2) (h : IsSingularModTwoOneCocycle a)
    {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    a (segmentOfPath p) = a (segmentOfPath q) := by
  let T₀ : C(SingularTriangle, X) :=
    H.toContinuousMap.comp ⟨fun z => (lower z, upper z), lower_continuous.prodMk upper_continuous⟩
  let T₁ : C(SingularTriangle, X) :=
    H.toContinuousMap.comp ⟨fun z => (upper z, lower z), upper_continuous.prodMk lower_continuous⟩
  have f₀ : T₀.comp (singularTriangleFace 2) = segmentOfPath p := by
    ext s
    change H (lower (singularTriangleFace 2 s),upper (singularTriangleFace 2 s)) = p (segmentParameter s)
    rw [(lower_face s).1,(upper_face s).1]
    exact H.toHomotopy.apply_zero _
  have f₁ : T₀.comp (singularTriangleFace 0) = segmentOfPath (Path.refl y) := by
    ext s
    change H (lower (singularTriangleFace 0 s),upper (singularTriangleFace 0 s)) = y
    rw [(lower_face s).2.1,(upper_face s).2.1]
    exact H.target _
  have f₂ : T₁.comp (singularTriangleFace 2) = segmentOfPath (Path.refl x) := by
    ext s
    change H (upper (singularTriangleFace 2 s),lower (singularTriangleFace 2 s)) = x
    rw [(lower_face s).1,(upper_face s).1]
    exact H.source _
  have f₃ : T₁.comp (singularTriangleFace 0) = segmentOfPath q := by
    ext s
    change H (upper (singularTriangleFace 0 s),lower (singularTriangleFace 0 s)) = q (segmentParameter s)
    rw [(lower_face s).2.1,(upper_face s).2.1]
    exact H.toHomotopy.apply_one _
  have diagonal : T₀.comp (singularTriangleFace 1) = T₁.comp (singularTriangleFace 1) := by
    ext s
    change H (lower (singularTriangleFace 1 s),upper (singularTriangleFace 1 s)) =
      H (upper (singularTriangleFace 1 s),lower (singularTriangleFace 1 s))
    rw [(lower_face s).2.2,(upper_face s).2.2]
  have l := h T₀
  have r := h T₁
  rw [f₀,f₁,path_constant_charge a h y,add_zero,diagonal] at l
  rw [f₂,f₃,path_constant_charge a h x,zero_add] at r
  exact l.trans r.symm

private def meanTime (u v : I) : I :=
  ⟨((u : ℝ) + (v : ℝ))/2, by constructor <;> linarith only [u.property.1,v.property.1,u.property.2,v.property.2]⟩

private theorem concat_at_left {x y z : X} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (meanTime 0 t) = p t := by
  rw [Path.trans_apply, dif_pos]
  · congr 1
    apply Subtype.ext
    change 2 * ((0 + (t : ℝ))/2) = (t : ℝ)
    ring
  · change (0 + (t : ℝ))/2 ≤ 1/2
    linarith only [t.property.2]

private theorem concat_at_right {x y z : X} (p : Path x y) (q : Path y z) (t : I) :
    (p.trans q) (meanTime t 1) = q t := by
  rw [Path.trans_apply]
  split_ifs with h
  · change ((t : ℝ) + 1)/2 ≤ 1/2 at h
    have ht : (t : ℝ) = 0 := by linarith only [t.property.1,h]
    have tz : t = 0 := Subtype.ext ht
    have mid : (⟨2 * (meanTime t 1 : ℝ), (mul_pos_mem_iff zero_lt_two).2
      ⟨(meanTime t 1).property.1, h⟩⟩ : I) = 1 := by
      apply Subtype.ext
      change 2 * (((t : ℝ) + 1)/2) = 1
      rw [ht]
      ring
    rw [mid,p.target,tz,q.source]
  · congr 1
    apply Subtype.ext
    change 2 * (((t : ℝ) + 1)/2) - 1 = (t : ℝ)
    ring

private theorem concat_charge (a : C(SingularSegment, X) → ZMod 2)
    (h : IsSingularModTwoOneCocycle a)
    {x y z : X} (p : Path x y) (q : Path y z) :
    a (segmentOfPath p) + a (segmentOfPath q) = a (segmentOfPath (p.trans q)) := by
  let T : C(SingularTriangle, X) := (p.trans q).toContinuousMap.comp
    ⟨fun s => meanTime (lower s) (upper s),
      ((continuous_subtype_val.comp lower_continuous).add
        (continuous_subtype_val.comp upper_continuous) |>.div_const (2:ℝ)).subtype_mk _⟩
  have l : T.comp (singularTriangleFace 2) = segmentOfPath p := by
    ext s
    change (p.trans q) (meanTime (lower (singularTriangleFace 2 s)) (upper (singularTriangleFace 2 s))) =
      p (segmentParameter s)
    rw [(lower_face s).1,(upper_face s).1,concat_at_left]
  have r : T.comp (singularTriangleFace 0) = segmentOfPath q := by
    ext s
    change (p.trans q) (meanTime (lower (singularTriangleFace 0 s)) (upper (singularTriangleFace 0 s))) =
      q (segmentParameter s)
    rw [(lower_face s).2.1,(upper_face s).2.1,concat_at_right]
  have d : T.comp (singularTriangleFace 1) = segmentOfPath (p.trans q) := by
    ext s
    change (p.trans q) (meanTime (lower (singularTriangleFace 1 s)) (upper (singularTriangleFace 1 s))) =
      (p.trans q) (segmentParameter s)
    rw [(lower_face s).2.2,(upper_face s).2.2]
    congr 1
    apply Subtype.ext
    change (((segmentParameter s : I) : ℝ) + (segmentParameter s : ℝ))/2 = (segmentParameter s : ℝ)
    ring
  simpa only [l,r,d] using h T

/-- Ordinary singular degree-one cocycles of the same simply connected space
are vertex coboundaries. The coefficients are precisely the spin signs. -/
theorem the_mod_two_singular_one_cocycle_on_the_actual_simply_connected_space_is_its_vertex_coboundary
    [SimplyConnectedSpace X] (a : C(SingularSegment,X)→ZMod 2)
    (h : IsSingularModTwoOneCocycle a) :
    ∃ b : X→ZMod 2, ∀ p : C(SingularSegment,X),
      a p = b (p (StdSimplex.single 1)) - b (p (StdSimplex.single 0)) := by
  classical
  let t : X := Classical.choice inferInstance
  let b : X→ZMod 2 := fun x=>a (segmentOfPath (PathConnectedSpace.somePath t x))
  refine ⟨b,?_⟩
  intro p
  let x := p (StdSimplex.single 0)
  let y := p (StdSimplex.single 1)
  let w : Path x y := {
    toFun := fun u => p (simplexLine u)
    continuous_toFun := p.continuous.comp simplexLine_continuous
    source' := by
      congr 1
      apply StdSimplex.ext
      ext i
      fin_cases i <;> simp [simplexLine,StdSimplex.duple,Finsupp.single_apply]
    target' := by
      congr 1
      apply StdSimplex.ext
      ext i
      fin_cases i <;> simp [simplexLine,StdSimplex.duple,Finsupp.single_apply] }
  have back : segmentOfPath w = p := by
    ext s
    change p (simplexLine (segmentParameter s)) = p s
    rw [line_parameter]
  let q := PathConnectedSpace.somePath t x
  let r := PathConnectedSpace.somePath t y
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (q.trans w) r
  have eq : b x + a p = b y := by
    change a (segmentOfPath q) + a p = a (segmentOfPath r)
    rw [←back,concat_charge a h q w]
    exact singular_homotopic_same_charge a h H
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq)

theorem the_genuine_finite_original_truncation_has_exact_mod_two_singular_first_cochains
    [SimplyConnectedSpace X] {Y I' : Type*} [TopologicalSpace Y]
    (C : I'→ActualTopologicalProductCollar X Y) (b : I'→ℝ)
    (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)))
    (J : Finset I') :
    let K := Set.Elem (actualCollarTruncationCore C b J)
    ∀ a : C(SingularSegment,K)→ZMod 2, IsSingularModTwoOneCocycle a →
      ∃ c : K→ZMod 2, ∀p : C(SingularSegment,K),
        a p = c (p (StdSimplex.single 1)) - c (p (StdSimplex.single 0)) := by
  intro K
  letI : SimplyConnectedSpace K := actual_finite_physical_collars_keep_truncation_simply_connected C b hb sep J
  exact the_mod_two_singular_one_cocycle_on_the_actual_simply_connected_space_is_its_vertex_coboundary

#print axioms the_mod_two_singular_one_cocycle_on_the_actual_simply_connected_space_is_its_vertex_coboundary
#print axioms the_genuine_finite_original_truncation_has_exact_mod_two_singular_first_cochains
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
