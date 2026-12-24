import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT

open Set Filter
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualAmbientOrbitRead_kernel
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ ψ : M → OrbitSpace H.flow H.outside,
      (∀ x : H.outside, ψ x.val = H.actualOrbitProjection x) ∧
      ContMDiffAt STModel CutModel ∞ ψ p.val ∧
      ∀ v : TVec p.val, mfderiv STModel CutModel ψ p.val v = 0 ↔
        ∃ s : ℝ, v = s • H.T p.val := by
  classical
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  obtain ⟨t,_,e,hf,hinv,coord,flow⟩ := H.actualSmoothAffineProduct
  let π : N → Q := H.actualOrbitProjection
  let enc : M → ℝ × Q := fun x => if h : x ∈ H.outside then e ⟨x,h⟩ else e p
  let dec : ℝ × Q → M := fun z => (e.symm z).val
  let ψ : M → Q := Prod.snd ∘ enc
  have henc (x : N) : enc x.val = e x := dite_eq_left x.property
  have hs : ContMDiffAt STModel (RModel.prod CutModel) ∞ enc p.val :=
    (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel.prod CutModel) (U:=N) (f:=enc)).mp
      ((hf.congr henc).contMDiffAt : ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun x : N => enc x.val) p)
  have hd : ContMDiff (RModel.prod CutModel) STModel ∞ dec :=
    (contMDiff_subtype_val (I:=STModel) (U:=N)).comp hinv
  have near : (dec ∘ enc) =ᶠ[𝓝 p.val] (id : M → M) := by
    filter_upwards [H.actualOutside_isOpen.mem_nhds p.property] with x hx
    let z : N := ⟨x,hx⟩
    exact (congrArg dec (henc z)).trans (congrArg Subtype.val (e.symm_apply_apply z))
  have encd : MDifferentiableAt STModel (RModel.prod CutModel) enc p.val :=
    hs.mdifferentiableAt (by simp)
  have decd : MDifferentiableAt (RModel.prod CutModel) STModel dec (enc p.val) :=
    hd.contMDiffAt.mdifferentiableAt (by simp)
  let D : TVec p.val →L[ℝ] (ℝ × SpaceModel) := mfderiv STModel (RModel.prod CutModel) enc p.val
  have left (v : TVec p.val) :
      mfderiv (RModel.prod CutModel) STModel dec (enc p.val) (D v) = v := by
    have heq : mfderiv STModel STModel (dec ∘ enc) p.val =
        (tangentSpaceCast STModel p.val ((dec ∘ enc) p.val) :
          TVec p.val →L[ℝ] TVec ((dec ∘ enc) p.val)) ∘L
          mfderiv STModel STModel (id : M → M) p.val := near.mfderiv_eq
    rw [mfderiv_id] at heq
    have h : mfderiv STModel STModel (dec ∘ enc) p.val v = v :=
      congrArg (fun A : TVec p.val →L[ℝ] TVec ((dec ∘ enc) p.val) => A v) heq
    exact (mfderiv_comp_apply p.val decd encd v).symm.trans h
  have DI : Function.Injective D := by
    intro v w h
    exact (left v).symm.trans ((congrArg (mfderiv (RModel.prod CutModel) STModel dec (enc p.val)) h).trans (left w))
  let c : ℝ → M := fun s => H.flow.eval s p.val
  have c0 : c 0 = p.val := H.flow.zero p.val
  have hpre : e.symm (t p,π p) = p :=
    (congrArg e.symm (coord (show N from p))).symm.trans (e.symm_apply_apply (show N from p))
  have hbase : H.flow.eval (t p) (e.symm (0,π p)).val = p.val :=
    (flow (t p) (π p)).symm.trans (congrArg Subtype.val hpre)
  have cenc (s : ℝ) : enc (c s) = (s+t p,π p) := by
    let x : N := ⟨c s,H.outside_stationary s p.property⟩
    have h : e.symm (s+t p,π p) = x := by
      apply Subtype.ext
      exact (flow (s+t p) (π p)).trans
        ((H.flow.add s (t p) (e.symm (0,π p)).val).trans (congrArg (H.flow.eval s) hbase))
    exact (henc x).trans ((congrArg e h).symm.trans (e.apply_symm_apply _))
  have W : enc ∘ c = fun s : ℝ => (s+t p,π p) := funext cenc
  obtain ⟨hc,generator⟩ := H.complete_generator p.val
  have cd : MDifferentiableAt RModel STModel c 0 := hc.contMDiffAt.mdifferentiableAt (by simp)
  have cv : mfderiv RModel STModel c 0 (1 : ℝ) = H.T p.val := by
    have hv := generator 0
    change mfderiv RModel STModel c 0 (1 : ℝ) = H.T (c 0) at hv
    rw [c0] at hv
    exact hv
  have timeD : HasMFDerivAt RModel RModel (fun s : ℝ => s+t p)
      0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).add_const (t p)).hasMFDerivAt
  have dT : D (H.T p.val) = ((1:ℝ),(0:SpaceModel)) := by
    calc
      _ = mfderiv RModel (RModel.prod CutModel) (enc ∘ c) 0 (1:ℝ) := by
        change mfderiv STModel (RModel.prod CutModel) enc p.val (H.T p.val) = _
        have h := mfderiv_comp_apply_of_eq (0:ℝ) encd cd c0 (1:ℝ)
        rw [cv] at h
        exact h.symm
      _ = _ := by
        rw [W,mfderiv_prodMk timeD.mdifferentiableAt mdifferentiableAt_const,
          timeD.mfderiv,mfderiv_const]
        rfl
  have read (v : TVec p.val) : mfderiv STModel CutModel ψ p.val v = (D v).2 := by
    calc
      _ = mfderiv (RModel.prod CutModel) CutModel (Prod.snd : ℝ × Q → Q) (enc p.val) (D v) :=
        mfderiv_comp_apply p.val mdifferentiableAt_snd encd v
      _ = _ := by
        have h : mfderiv (RModel.prod CutModel) CutModel (Prod.snd : ℝ × Q → Q) (enc p.val) =
            ContinuousLinearMap.snd ℝ ℝ SpaceModel := mfderiv_snd
        exact congrArg (fun A : (ℝ × SpaceModel) →L[ℝ] SpaceModel => A (D v)) h
  refine ⟨ψ,fun x => (congrArg Prod.snd (henc x)).trans (congrArg Prod.snd (coord x)),
    contMDiff_snd.contMDiffAt.comp p.val hs,?_⟩
  intro v
  constructor
  · intro h
    let s := (D v).1
    refine ⟨s,DI ?_⟩
    rw [map_smul,dT]
    apply Prod.ext
    · change s = s*1
      rw [mul_one]
    · change (D v).2 = s • (0 : SpaceModel)
      rw [smul_zero]
      exact (read v).symm.trans h
  · rintro ⟨s,rfl⟩
    rw [read,map_smul,dT]
    change s • (0 : SpaceModel) = 0
    exact smul_zero _

end EMClassification

#print axioms EMClassification.ClassificationInput.actualAmbientOrbitRead_kernel
