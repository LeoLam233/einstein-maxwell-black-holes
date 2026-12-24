import C30RSeatSpin.OriginalPhysicalTheActualSingularAngularCyclesEraseEveryFinitelyGeneratedRealPeriodOnTheirOwnCarrier

/-! A period on the actual angular path groupoid. The three sides of
the same singular simplex satisfy the path composition law by contracting
the standard parameter triangle, not the physical angular surface.
Finite generation is required only for the image subgroup of real
periods. The original mod-two fillings then make the actual period
a vertex difference on every path, without assuming a spherical model. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity unitInterval
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]
local notation "Pq" => Path.Homotopic.Quotient

private def nativeAngularSegmentPath (s : C(SingularSegment,X)) :
    Path (s (StdSimplex.single 0)) (s (StdSimplex.single 1)) where
  toContinuousMap := s.comp ⟨StdSimplex.homeomorphI.symm,StdSimplex.homeomorphI.symm.continuous⟩
  source' := by
    change s (StdSimplex.homeomorphI.symm 0)=s (StdSimplex.single 0)
    rw [StdSimplex.homeomorphI_symm_zero]
  target' := by
    change s (StdSimplex.homeomorphI.symm 1)=s (StdSimplex.single 1)
    rw [StdSimplex.homeomorphI_symm_one]

private def nativeStandardTriangleEdge (j : Fin 3) :
    Path (StdSimplex.single (j.succAbove (0:Fin 2)) : SingularTriangle)
      (StdSimplex.single (j.succAbove (1:Fin 2)) : SingularTriangle) where
  toContinuousMap := (singularTriangleFace j).comp ⟨StdSimplex.homeomorphI.symm,StdSimplex.homeomorphI.symm.continuous⟩
  source' := by
    change singularTriangleFace j (StdSimplex.homeomorphI.symm 0)=_
    rw [StdSimplex.homeomorphI_symm_zero]
    exact StdSimplex.map_single _ _
  target' := by
    change singularTriangleFace j (StdSimplex.homeomorphI.symm 1)=_
    rw [StdSimplex.homeomorphI_symm_one]
    exact StdSimplex.map_single _ _

private theorem native_parameter_triangle_is_contractible :
    ContractibleSpace SingularTriangle := by
  let o : SingularTriangle := StdSimplex.single 0
  let F (p : I×SingularTriangle) : SingularTriangle :=
    convexCombPair (R:=ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 o
  have FC : Continuous F := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
    unfold Function.comp
    apply continuous_pi
    intro i
    simp only [F,unitInterval.coe_symm_eq,StdSimplex.weights_convexCombPair,Finsupp.coe_add,
      Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  apply (contractible_iff_id_nullhomotopic SingularTriangle).mpr
  refine ⟨o,⟨⟨⟨F,FC⟩,?_,?_⟩⟩⟩
  · intro x
    simp [F]
  · intro x
    simp [F]

private theorem originalAngularPeriod_cast (a : ∀ {x y:X},Pq x y→ℝ)
    {x y x' y' : X} (p : Pq x y) (hx : x'=x) (hy : y'=y) :
    a (p.cast hx hy)=a p := by
  cases hx
  cases hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem physical_singular_triangle_obeys_the_same_path_period
    (a : ∀ {x y:X},Pq x y→ℝ)
    (trans : ∀ {x y z:X} (p : Pq x y) (q : Pq y z),a (p.trans q)=a p+a q)
    (z : C(SingularTriangle,X)) :
    a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace 2))))+
      a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace 0))))=
      a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace 1)))) := by
  let _ : ContractibleSpace SingularTriangle := native_parameter_triangle_is_contractible
  let f₀₁ : Path (StdSimplex.single (0:Fin 3)) (StdSimplex.single (1:Fin 3)) :=
    nativeStandardTriangleEdge 2
  let f₁₂ : Path (StdSimplex.single (1:Fin 3)) (StdSimplex.single (2:Fin 3)) :=
    nativeStandardTriangleEdge 0
  let f₀₂ : Path (StdSimplex.single (0:Fin 3)) (StdSimplex.single (2:Fin 3)) :=
    nativeStandardTriangleEdge 1
  have hom := (SimplyConnectedSpace.paths_homotopic (f₀₁.trans f₁₂) f₀₂).map z
  rw [Path.map_trans] at hom
  have eq := (Path.Homotopic.Quotient.eq).mpr hom
  rw [Path.Homotopic.Quotient.mk_trans] at eq
  have read (j : Fin 3) :
      a (Path.Homotopic.Quotient.mk ((nativeStandardTriangleEdge j).map z.continuous))=
        a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace j)))) := by
    let s := z.comp (singularTriangleFace j)
    have hx : z (StdSimplex.single (j.succAbove (0:Fin 2))) = s (StdSimplex.single 0) :=
      congrArg z (StdSimplex.map_single (0:Fin 2) j.succAbove).symm
    have hy : z (StdSimplex.single (j.succAbove (1:Fin 2))) = s (StdSimplex.single 1) :=
      congrArg z (StdSimplex.map_single (1:Fin 2) j.succAbove).symm
    have pathEq : (nativeAngularSegmentPath s).cast hx hy =
        (nativeStandardTriangleEdge j).map z.continuous := by
      ext t
      rfl
    rw [←pathEq,Path.Homotopic.Quotient.mk_cast]
    exact originalAngularPeriod_cast a _ hx hy
  rw [←read 2,←read 0,←read 1]
  change a (Path.Homotopic.Quotient.mk (f₀₁.map z.continuous))+a (Path.Homotopic.Quotient.mk (f₁₂.map z.continuous))=
    a (Path.Homotopic.Quotient.mk (f₀₂.map z.continuous))
  rw [←trans,eq]

private theorem the_true_integer_period_subgroup_inside_its_finite_room_envelope_is_finite
    (P : AddSubgroup ℝ) (s : Finset ℝ)
    (le : P ≤ AddSubgroup.closure (s : Set ℝ)) : Module.Finite ℤ P := by
  let W := AddSubgroup.closure (s : Set ℝ)
  let T := W.toIntSubmodule
  have Wf : W.FG := ⟨s,rfl⟩
  have Tf : T.FG := (Submodule.fg_iff_addSubgroup_fg T).2 (by
    change W.toIntSubmodule.toAddSubgroup.FG
    rwa [AddSubgroup.toIntSubmodule_toAddSubgroup])
  let _ : Module.Finite ℤ T := Module.Finite.of_fg Tf
  let J : P.toIntSubmodule →ₗ[ℤ] T := Submodule.inclusion (show P.toIntSubmodule ≤ T from le)
  have Ji : Injective J := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z:T=>(z:ℝ)) h
  exact Module.Finite.of_injective J Ji

theorem the_same_true_angular_path_period_with_finitely_generated_real_range_is_its_own_anchored_vertex_difference
    [PathConnectedSpace X] (b : X)
    (a : ∀ {x y:X},Pq x y→ℝ)
    (trans : ∀ {x y z:X} (p : Pq x y) (q : Pq y z),a (p.trans q)=a p+a q)
    (symm : ∀ {x y:X} (p : Pq x y),a p.symm= -a p)
    (baseRefl : a (Path.Homotopic.Quotient.refl b)=0)
    (roomShifts : Finset ℝ)
    (envelope : ∀ q : Pq b b,a q∈AddSubgroup.closure (roomShifts : Set ℝ))
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z) :
    (∀ q : Pq b b,a q=0) ∧ ∃ u : X→ℝ,u b=0 ∧
      ∀ {x y:X} (q : Pq x y),a q=u y-u x := by
  classical
  let P : AddSubgroup ℝ := {
    carrier := {t | ∃ q : Pq b b,a q=t}
    zero_mem' := ⟨Path.Homotopic.Quotient.refl b,baseRefl⟩
    add_mem' := by
      rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
      exact ⟨p.trans q,trans p q⟩
    neg_mem' := by
      rintro _ ⟨p,rfl⟩
      exact ⟨p.symm,symm p⟩ }
  have rangeP (t : ℝ) : t∈P ↔ ∃ q : Pq b b,a q=t := Iff.rfl
  letI : Module.Finite ℤ P :=
    the_true_integer_period_subgroup_inside_its_finite_room_envelope_is_finite P roomShifts (by
      intro t ht
      obtain ⟨q,rfl⟩ := (rangeP t).1 ht
      exact envelope q)
  let f (x : X) : Pq b x := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b x)
  let u : X→ℝ := fun x=>a (f x)
  let close {x y : X} (q : Pq x y) : Pq b b := ((f x).trans q).trans (f y).symm
  let S (s : C(SingularSegment,X)) : P :=
    ⟨a (close (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath s))), (rangeP _).2 ⟨_,rfl⟩⟩
  have row {x y : X} (q : Pq x y) : a (close q)=u x+a q-u y := by
    unfold close u
    rw [trans,trans,symm,sub_eq_add_neg]
  have tri (z : C(SingularTriangle,X)) : S (z.comp (singularTriangleFace 2))+
      S (z.comp (singularTriangleFace 0))=S (z.comp (singularTriangleFace 1)) := by
    apply Subtype.ext
    change a (close (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace 2)))))+
      a (close (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace 0)))))=
      a (close (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath (z.comp (singularTriangleFace 1)))))
    rw [row,row,row]
    have v (i : Fin 3) (j : Fin 2) : (z.comp (singularTriangleFace i)) (StdSimplex.single j)=
        z (StdSimplex.single (i.succAbove j)) := congrArg z (StdSimplex.map_single j i.succAbove)
    rw [congrArg u (v 2 0),congrArg u (v 2 1),congrArg u (v 0 0),
      congrArg u (v 0 1),congrArg u (v 1 0),congrArg u (v 1 1)]
    simp only [show (2:Fin 3).succAbove (0:Fin 2)=(0:Fin 3) from rfl,
      show (2:Fin 3).succAbove (1:Fin 2)=(1:Fin 3) from rfl,
      show (0:Fin 3).succAbove (0:Fin 2)=(1:Fin 3) from rfl,
      show (0:Fin 3).succAbove (1:Fin 2)=(2:Fin 3) from rfl,
      show (1:Fin 3).succAbove (0:Fin 2)=(0:Fin 3) from rfl,
      show (1:Fin 3).succAbove (1:Fin 2)=(2:Fin 3) from rfl]
    linarith only [physical_singular_triangle_obeys_the_same_path_period a trans z]
  have onto (c : P) : ∃ s : C(SingularSegment,X),
      s (StdSimplex.single 1)=s (StdSimplex.single 0) ∧ S s=c := by
    obtain ⟨q,hq⟩ := (rangeP c).1 c.property
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective q
    let s : C(SingularSegment,X) := p.toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩
    have h₀ : s (StdSimplex.single 0)=b := by
      change p (StdSimplex.homeomorphI (StdSimplex.single 0))=b
      rw [StdSimplex.homeomorphI_single_zero,p.source]
    have h₁ : s (StdSimplex.single 1)=b := by
      change p (StdSimplex.homeomorphI (StdSimplex.single 1))=b
      rw [StdSimplex.homeomorphI_single_one,p.target]
    have pathEq : (nativeAngularSegmentPath s).cast h₀.symm h₁.symm=p := by
      ext t
      change p (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t))=p t
      rw [StdSimplex.homeomorphI.apply_symm_apply]
    have raw : a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath s))=(c:ℝ) := by
      rw [←originalAngularPeriod_cast a _ h₀.symm h₁.symm,←Path.Homotopic.Quotient.mk_cast,pathEq,hp,hq]
    refine ⟨s,h₁.trans h₀.symm,?_⟩
    apply Subtype.ext
    change a (close (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath s)))=c.val
    rw [row,raw,congrArg u h₀,congrArg u h₁]
    ring
  have no := the_same_filled_angular_singular_edges_force_the_whole_finitely_generated_group_of_actual_real_periods_to_vanish P S tri filled onto
  have vanish (q : Pq b b) : a q=0 := by
    let v : P := ⟨a q,(rangeP _).2 ⟨q,rfl⟩⟩
    exact congrArg (fun r:P=>(r:ℝ)) (no v)
  refine ⟨vanish,u,vanish (f b),?_⟩
  intro x y q
  linarith only [row q,vanish (close q)]

#print axioms the_same_true_angular_path_period_with_finitely_generated_real_range_is_its_own_anchored_vertex_difference
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
