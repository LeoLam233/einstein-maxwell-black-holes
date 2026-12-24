import C30RTod5TheActualOriginalStationarySectionPaysTheSpacelikeMeridianSquareInItsOwnRealRegularFiniteWriterR4
import C30RTod5TheSameActualSpacelikeFiniteMeridianProducesItsOwnRegularPositiveHalfGraphBeforeOddReflectionR3

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "P3" => (ℝ×Ω)
local notation "I₃" => 𝓘(ℝ,P3)
variable {M S Z:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [TopologicalSpace Z][ChartedSpace V Z][IsManifold CutModel ∞ Z]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- On a fixed genuinely written finite collar the original section
itself supplies its own regular radius inverse. The positive meridian
square is inherited from the actual old spacelike section and not
assumed again in the chosen signed physical frame. -/
theorem c30rTod5_the_true_old_finite_section_itself_produces_the_physical_regular_meridian_inverse_before_reflection
    (X:E→M)(B:Cov2)(σ:Z→M)(q:P3→Z)(O:Set Ω)(Oo:IsOpen O)
    (δ b:ℝ)(dp:0<δ)(bp:0≤b)(t:P3→ℝ):
    let U:Set P3:=Ioo (0:ℝ) δ×ˢO
    let C:=c30rTod5CanonicalTravelSlots
    let X₁:=fun p:P3=>p.1*Real.cosh (t p)
    let W₀:=fun p:P3=>p.1*Real.sinh (t p)
    let F:=fun p:P3=>C.symm (W₀ p,X₁ p,p.2)
    ContDiffOn ℝ ∞ t U → (∀p∈U,|t p|≤b) →
    (∀p∈U,MDifferentiableAt NativeSpaceTimeModel STModel X (F p)) →
    (∀p∈U,MDifferentiableAt I₃ CutModel q p) →
    (∀p∈U,MDifferentiableAt CutModel STModel σ (q p)) →
    (∀p∈U,X (F p)=σ (q p)) →
    (∀p∈U,B (F p)=restMassActualNativeSpacetimeTensorPull X H.g (F p)) →
    (∀p∈U,∀a:TangentSpace CutModel (q p),let u:=mfderiv CutModel STModel σ (q p) a
      0≤H.g (σ (q p)) u u) →
    (∀p∈U,chartB B (F p) (C.symm (1,0,0)) (C.symm (1,0,0))<0) →
    let Vpos:Set P3:=Ioo (0:ℝ) (δ/2)×ˢO
    ∃ρ w:P3→ℝ,ContDiffOn ℝ ∞ ρ Vpos ∧ ContDiffOn ℝ ∞ w Vpos ∧
      (∀p∈Vpos,(ρ p,p.2)∈U ∧ X₁ (ρ p,p.2)=p.1 ∧ w p=W₀ (ρ p,p.2) ∧
        |w p|≤(1-Real.exp (-2*b))*p.1 ∧
        ∀a∈Ioo (0:ℝ) δ,X₁ (a,p.2)=p.1→a=ρ p) ∧
      ∀p∈U,0<deriv (fun r=>X₁ (r,p.2)) p.1:=by
  intro U C X₁ W₀ F ts hb xs qs ss equal raw spa tt Vpos
  let P:=ℝ×ℝ×Ω
  let A:=fun p:P3=>(W₀ p,X₁ p,p.2)
  let G:=fun z:P=>(chartB B (C.symm z)).bilinearComp C.symm.toContinuousLinearMap C.symm.toContinuousLinearMap
  have Uo:IsOpen U:=isOpen_Ioo.prod Oo
  have WS:ContDiffOn ℝ ∞ W₀ U:=contDiff_fst.contDiffOn.mul (Real.contDiff_sinh.comp_contDiffOn ts)
  have XS:ContDiffOn ℝ ∞ X₁ U:=contDiff_fst.contDiffOn.mul (Real.contDiff_cosh.comp_contDiffOn ts)
  have FS:ContDiffOn ℝ ∞ F U:=C.symm.contDiff.comp_contDiffOn (WS.prodMk (XS.prodMk contDiff_snd.contDiffOn))
  apply c30rTod5_the_same_finite_spacelike_meridian_regraphs_in_its_own_regular_radius_on_a_whole_positive_half_room
    O Oo δ b dp bp t G ts hb tt
  intro p hp
  let line:=fun r:ℝ=>(r,p.2)
  have p0:line p.1=p:=Prod.eta p
  have ld:HasDerivAt line (1,0) p.1:=(hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have wc:DifferentiableAt ℝ (W₀∘line) p.1:=
    ((WS.contDiffAt (Uo.mem_nhds (p0.symm ▸ hp))).differentiableAt (by simp)).comp p.1 ld.differentiableAt
  have xc:DifferentiableAt ℝ (X₁∘line) p.1:=
    ((XS.contDiffAt (Uo.mem_nhds (p0.symm ▸ hp))).differentiableAt (by simp)).comp p.1 ld.differentiableAt
  let W':=deriv (W₀∘line) p.1
  let X':=deriv (X₁∘line) p.1
  have ad:HasDerivAt (A∘line) (W',X',0) p.1:=
    wc.hasDerivAt.prodMk (xc.hasDerivAt.prodMk (hasDerivAt_const p.1 p.2))
  have fd:DifferentiableAt ℝ F p:=(FS.contDiffAt (Uo.mem_nhds hp)).differentiableAt (by simp)
  have fd':DifferentiableAt ℝ F (line p.1):=p0.symm ▸ fd
  have df:HasDerivAt (F∘line) (fderiv ℝ F (line p.1) (1,0)) p.1:=
    fd'.hasFDerivAt.comp_hasDerivAt p.1 ld
  have ff:HasDerivAt (F∘line) (C.symm (W',X',0)) p.1:=
    C.symm.hasFDerivAt.comp_hasDerivAt p.1 ad
  have eq:=df.unique ff
  rw [p0] at eq
  have n:=c30rTod5_the_actual_old_finite_meridian_in_its_true_regular_writer_gets_the_same_spacelike_square_from_the_original_section
    X F σ q p B fd (xs p hp) (qs p hp) (ss p hp)
    ((Uo.eventually_mem hp).mono (fun a ha=>equal a ha)) (raw p hp) (spa p hp) (1,0)
  rw [eq] at n
  exact n

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_old_finite_section_itself_produces_the_physical_regular_meridian_inverse_before_reflection
