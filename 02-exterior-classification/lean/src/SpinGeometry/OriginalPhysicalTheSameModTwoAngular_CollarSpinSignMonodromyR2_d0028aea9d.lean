import C30RSeatSpin.OriginalPhysicalFirstSingularPrismUsesItsTwoActualOrderedTriangles
import integration_tod3.SpinActualSphericalSignCover

/-! The collar sign obstruction is really a mod-two degree-one obstruction.
Singular fillings on the actual angular carrier kill all its double-cover
monodromy, even before the underlying physical angle surface is recognized
as a sphere. The sign read is the one from the original physical Spin
comparisons. This is separate from existence of a stable reference frame. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Convexity unitInterval Bundle
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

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

private theorem originalAngularPeriod_cast (a : ∀ {x y:X},Pq x y→ZMod 2)
    {x y x' y' : X} (p : Pq x y) (hx : x'=x) (hy : y'=y) :
    a (p.cast hx hy)=a p := by
  cases hx
  cases hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem physical_singular_triangle_obeys_the_same_path_period
    (a : ∀ {x y:X},Pq x y→ZMod 2)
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

private theorem angular_mod_two_cocycle_on_the_actual_native_boundary
    (a : C(NativeSimplex 1,X)→ZMod 2)
    (tri : ∀ z : C(NativeSimplex 2,X),a (z.comp (singularTriangleFace 2))+
      a (z.comp (singularTriangleFace 0))=a (z.comp (singularTriangleFace 1)))
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (s : C(NativeSimplex 1,X)) (closed : s (StdSimplex.single 1)=s (StdSimplex.single 0)) :
    a s=0 := by
  let L : NativeChain X 1 →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _ (a s))
  have row (t : C(NativeSimplex 1,X)) : L (nativeGenerator t)=a t := by
    change (Finsupp.lsum (ZMod 2) (fun q : C(NativeSimplex 1,X)=>
      LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) (a q))) (Finsupp.single t 1)=a t
    rw [Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
  have van : L.comp (nativeDel2 X)=0 := by
    apply Finsupp.lhom_ext
    intro t r
    have basis : Finsupp.single t r=r • nativeGenerator t := by
      simp [nativeGenerator,Finsupp.smul_single]
    have eval : (L.comp (nativeDel2 X)) (nativeGenerator t)=0 := by
      rw [LinearMap.comp_apply,nativeDel2_on_pointed_simplex,map_sub,map_add,row,row,row,tri,sub_self]
    rw [basis,map_smul,eval,smul_zero,LinearMap.zero_apply]
  have loop : nativeDel1 X (nativeGenerator s)=0 := by
    rw [nativeDel1_on_pointed_simplex,closed,sub_self]
  obtain ⟨v,hv⟩ := filled _ loop
  rw [←row s,←hv]
  exact LinearMap.congr_fun van v

theorem the_same_actual_mod_two_angular_fillings_kill_each_double_cover_path_period
    (a : ∀ {x y:X},Pq x y→ZMod 2)
    (trans : ∀ {x y z:X} (p : Pq x y) (q : Pq y z),a (p.trans q)=a p+a q)
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (b : X) (q : Pq b b) :
    a q=0 := by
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
  have read : a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath s))=a q := by
    rw [←originalAngularPeriod_cast a _ h₀.symm h₁.symm,←Path.Homotopic.Quotient.mk_cast,pathEq,hp]
  rw [←read]
  exact angular_mod_two_cocycle_on_the_actual_native_boundary
    (fun w=>a (Path.Homotopic.Quotient.mk (nativeAngularSegmentPath w)))
      (physical_singular_triangle_obeys_the_same_path_period a trans) filled s (h₁.trans h₀.symm)

private theorem every_injective_mod_two_relabelling_is_translation
    (f : ZMod 2→ZMod 2) (inj : Injective f) (x : ZMod 2) :
    f x=f 0+x := by
  have cases₂ : ∀ v:ZMod 2, v=0 ∨ v=1 := by decide
  rcases cases₂ x with rfl|rfl
  · rw [add_zero]
  · rcases cases₂ (f 0) with h|h <;> rcases cases₂ (f 1) with k|k
    · exact (one_ne_zero (inj (k.trans h.symm))).elim
    · rw [h,k,zero_add]
    · rw [h,k]; decide
    · exact (one_ne_zero (inj (k.trans h.symm))).elim

/-- No simple connectivity premise: only the original filled mod-two
cycles and pointwise two-element fibres of this very covering. -/
theorem the_real_two_sheet_cover_has_its_own_continuous_section_when_the_same_mod_two_cycles_fill
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {E : Type*} [TopologicalSpace E] (p : E→X) (cov : IsCoveringMap p)
    (F : ∀y:X,(p ⁻¹' {y})≃ZMod 2)
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (b : X) (e₀ : E) (base : p e₀=b) :
    ∃ s : C(X,E),s b=e₀ ∧ p ∘ s=id := by
  let read {x y:X} (q : Pq x y) (z : ZMod 2) : ZMod 2 := F y (cov.monodromy q ((F x).symm z))
  let a {x y:X} (q : Pq x y) : ZMod 2 := read q 0
  have tr {x y:X} (q : Pq x y) (z : ZMod 2) : read q z=a q+z :=
    every_injective_mod_two_relabelling_is_translation _ ((F y).injective.comp
      ((cov.monodromy_bijective q).1.comp (F x).symm.injective)) z
  have moved {x y:X} (q : Pq x y) (z : p ⁻¹' {x}) :
      F y (cov.monodromy q z)=a q+F x z := by
    have H := tr q (F x z)
    unfold read at H
    rwa [Equiv.symm_apply_apply] at H
  have step {x y z:X} (q : Pq x y) (r : Pq y z) :
      a (q.trans r)=a q+a r := by
    change F z (cov.monodromy (q.trans r) ((F x).symm 0))=_
    rw [cov.monodromy_trans_apply,moved r]
    change a r+a q=a q+a r
    exact add_comm _ _
  have same {y:X} (q r : Pq b y) : a q=a r := by
    have h := the_same_actual_mod_two_angular_fillings_kill_each_double_cover_path_period @a @step filled b (q.trans r.symm)
    have k := the_same_actual_mod_two_angular_fillings_kill_each_double_cover_path_period @a @step filled b (r.trans r.symm)
    rw [step] at h k
    exact add_right_cancel (h.trans k.symm)
  have uniqueEnd : ∀ (γ γ' : C(unitInterval,X)) (Γ Γ' : C(unitInterval,E)),
      γ 0=b→γ' 0=b→Γ 0=e₀→Γ' 0=e₀→
      p ∘ Γ=(ContinuousMap.id X).comp γ→p ∘ Γ'=(ContinuousMap.id X).comp γ'→
      γ 1=γ' 1→Γ 1=Γ' 1 := by
    intro γ γ' Γ Γ' γ₀ γ'₀ Γ₀ Γ'₀ works works' ends
    have q : Γ=cov.liftPath γ e₀ (γ₀.trans base.symm) :=
      (cov.eq_liftPath_iff' _).2 ⟨by simpa only [ContinuousMap.id_comp] using works,Γ₀⟩
    have r : Γ'=cov.liftPath γ' e₀ (γ'₀.trans base.symm) :=
      (cov.eq_liftPath_iff' _).2 ⟨by simpa only [ContinuousMap.id_comp] using works',Γ'₀⟩
    let P : Path b (γ 1) := ⟨γ,γ₀,rfl⟩
    let Q : Path b (γ 1) := ⟨γ',γ'₀,ends.symm⟩
    let e : p ⁻¹' {b} := ⟨e₀,base⟩
    have H : cov.monodromy (Path.Homotopic.Quotient.mk P) e=
        cov.monodromy (Path.Homotopic.Quotient.mk Q) e := by
      apply (F (γ 1)).injective
      rw [moved,moved,same (Path.Homotopic.Quotient.mk P) (Path.Homotopic.Quotient.mk Q)]
    rw [q,r]
    exact congrArg Subtype.val H
  obtain ⟨s,hs,_⟩ := cov.isLocalHomeomorph.existsUnique_continuousMap_lifts (ContinuousMap.id X) b e₀ base
    (fun γ γ₀=>by
      obtain ⟨Γ,proj,atZero⟩ := cov.exists_path_lifts γ e₀ (γ₀.trans base.symm)
      exact ⟨Γ,atZero,by simpa only [ContinuousMap.id_comp] using proj⟩)
    uniqueEnd
  exact ⟨s,hs.1,hs.2⟩

theorem the_same_original_sign_cover_has_locally_constant_gauges_from_its_own_mod_two_angular_fillings
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [PathConnectedSpace B]
    (A : ActualSignCocycleCover B) (b : B)
    (filled : ∀ z : NativeChain B 1,nativeDel1 B z=0→∃v : NativeChain B 2,nativeDel2 B v=z) :
    ∃ a : B→B→ZMod 2,
      (∀ i x,x∈A.U i→a i=ᶠ[𝓝 x] fun _=>a i x) ∧
      ∀ i j x,x∈A.U i ∩ A.U j→a j x-a i x=A.sign i j x := by
  let D := ULift.{0} (ZMod 2)
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let τ (i j x : B) (d : D) : D := ULift.up (d.down+A.sign i j x)
  have cont (i j : B) : ContinuousOn (fun z : B×D=>τ i j z.1 z.2)
      ((A.U i ∩ A.U j) ×ˢ univ) := by
    intro z hz
    have u := (A.localSign i j z.1 hz.1).comp_tendsto
      (continuous_fst.continuousAt : ContinuousAt (fun y : B×D=>y.1) z)
    have v := (continuous_snd.continuousAt : ContinuousAt (fun y : B×D=>y.2) z).eventually
      ((isOpen_discrete {z.2}).mem_nhds (by simp))
    have t : (fun y : B×D=>τ i j y.1 y.2)=ᶠ[𝓝 z] fun _=>τ i j z.1 z.2 := by
      filter_upwards [u,v] with y hy hz
      change A.sign i j y.1=A.sign i j z.1 at hy
      change y.2=z.2 at hz
      unfold τ
      rw [hy,hz]
    exact (show ContinuousAt (fun y : B×D=>τ i j y.1 y.2) z from
      tendsto_const_nhds.congr' t.symm).continuousWithinAt
  let Z : FiberBundleCore B B D :=
    { baseSet := A.U
      isOpen_baseSet := A.open_U
      indexAt := id
      mem_baseSet_at := A.mem_U
      coordChange := τ
      coordChange_self := by
        intro i x hx d
        change ULift.up (d.down + A.sign i i x)=d
        rw [A.self i x hx,add_zero]
      continuousOn_coordChange := cont
      coordChange_comp := by
        intro i j k x hx d
        change ULift.up (d.down+A.sign i j x+A.sign j k x)=ULift.up (d.down+A.sign i k x)
        congr 1
        have V : x∈A.U i ∩ A.U j ∩ A.U k := hx
        rw [add_assoc,A.cycle i j k x V.1.1 V.1.2 V.2] }
  have cover : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap (fun x=>⟨Z.localTriv x,A.mem_U x⟩)
  let z₀ : Z.TotalSpace := ⟨b,ULift.up 0⟩
  let F (x : B) : (Z.proj ⁻¹' {x}) ≃ ZMod 2 :=
    { toFun := fun v=>v.val.2.down
      invFun := fun d=>⟨⟨x,ULift.up d⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨y,d⟩,eq⟩
        change y=x at eq
        subst y
        rfl
      right_inv := fun _=>rfl }
  obtain ⟨S,_,proj⟩ := the_real_two_sheet_cover_has_its_own_continuous_section_when_the_same_mod_two_cycles_fill
    Z.proj cover F filled b z₀ rfl
  have sz (x : B) : (S x).1=x := congrFun proj x
  let a (i x : B) := ((Z.localTriv i) (S x)).2.down
  have read (i x : B) : a i x=(S x).2.down+A.sign x i x := by
    change (S x).2.down+A.sign (S x).1 i (S x).1=_
    rw [sz]
  refine ⟨a,?_,?_⟩
  · intro i x hx
    let e := Z.localTriv i
    have ex : S x∈e.source := by
      rw [e.source_eq]
      change (S x).1∈A.U i
      rwa [sz]
    have c : ContinuousAt (fun y=>(e (S y)).2) x := continuous_snd.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds ex)).comp S.continuous.continuousAt)
    have d : {(e (S x)).2}∈𝓝 (e (S x)).2 := (isOpen_discrete _).mem_nhds (by simp)
    filter_upwards [c.eventually d] with y hy
    exact congrArg ULift.down hy
  · intro i j x hx
    rw [read i x,read j x,←A.cycle x i j x (A.mem_U x) hx.1 hx.2]
    abel

#print axioms the_same_actual_mod_two_angular_fillings_kill_each_double_cover_path_period
#print axioms the_real_two_sheet_cover_has_its_own_continuous_section_when_the_same_mod_two_cycles_fill
#print axioms the_same_original_sign_cover_has_locally_constant_gauges_from_its_own_mod_two_angular_fillings
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
