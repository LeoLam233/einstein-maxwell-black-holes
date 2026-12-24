import C30RTod5OneTrueSignedNormalChartPaysTheSmoothPolarPositiveRoomAtEveryAngleAndAllSmallPhysicalRadiiR5
import C30RTod5TheLiteralBalancedZeroTimeFibreOfAnyTrueEndPaysOneSmoothLogOrbitChartByItsOwnFourDimensionalInverseR3
import C30RSeatEndsTheExactHomeomorphismFromAWhollyAttainedComponentToItsOwnSeparatedPhysicalOriginsTransportsTheirGenuineAngularManifoldWithoutChangingAnyLabel

namespace EMClassification.Tod4
open Set Filter Function Topology
open C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (ModelWithCorners.prod RModel I₂)
local notation "I₄" => (ModelWithCorners.prod RModel I₃)
local notation "N₄" => (ModelWithCorners.prod I₂ I₂)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The original label is not replaced by a separately chosen
sphere. Transport the angular atlas by the *given* measured
correspondence and use its very same signed physical inverse at
each true positive diagonal. -/
theorem c30rTod5_a_fixed_measured_angular_correspondence_and_its_actual_two_normal_tube_make_the_true_late_orbit_product_smooth_on_the_original_clock_zero_label
    {H:ClassificationInput (M:=M) (S:=S)}{C K:Type*}[TopologicalSpace C]
    [TopologicalSpace K][CompactSpace K][ChartedSpace Ω K][IsManifold I₂ ∞ K]
    (mark:C≃ₜK)(P:StationaryFlow C)
    (PK:ℝ×K→K)(pkt:ContMDiff I₃ I₂ ∞ PK)
    (label:∀s y,PK (s,mark y)=mark (P.eval s y))
    (κ:ℝ)(κp:0<κ)(Y:Ω×K→M)
    (near:∀y:K,∀ᶠ z:Ω×K in 𝓝 (0,y),0<z.1.1→0<z.1.2→
      ∃E:OpenPartialHomeomorph (Ω×K) M,z∈E.source∧Y=ᶠ[𝓝 z]E∧
        ContMDiffAt N₄ STModel ∞ Y z∧ContMDiffAt STModel N₄ ∞ E.symm (Y z))
    (ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×C,∀s,
       Y ((r*Real.exp (κ*(w.1+s)),r*Real.exp (-(κ*(w.1+s)))),mark (P.eval s w.2))=
       H.flow.eval s (Y ((r*Real.exp (κ*w.1),r*Real.exp (-(κ*w.1))),mark w.2)))
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))(l:ℝ)
    (target:k.target=Ioi l×ˢ(univ:Set C))
    (read:∀s>l,∀y:C,∃h:Y ((Real.exp (-s),Real.exp (-s)),mark y)∈H.outside,
      k.symm (s,y)=H.actualOrbitProjection ⟨Y ((Real.exp (-s),Real.exp (-s)),mark y),h⟩):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    ∃ch:ChartedSpace Ω C,letI:ChartedSpace Ω C:=ch
    IsManifold I₂ ∞ C ∧ ContMDiff I₂ I₂ ∞ mark ∧ ContMDiff I₂ I₂ ∞ mark.symm ∧
    ∃a≥l,∀s>a,∀y:C,ContMDiffAt I₃ CutModel ∞ k.symm (s,y) ∧
      ContMDiffAt CutModel I₃ ∞ k (k.symm (s,y)):=by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  obtain ⟨ch,man,fs,bs⟩:=
    transport_the_original_positive_angle_manifold_through_the_exact_same_homeomorphism_of_its_counted_material_labels mark
  letI:ChartedSpace Ω C:=ch
  letI:IsManifold I₂ ∞ C:=man
  let g:ℝ×(ℝ×C)≃ₜℝ×(ℝ×K):=(Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr mark)
  have gs:ContMDiff I₄ I₄ ∞ g:=
    contMDiff_fst.prodMk ((contMDiff_fst.prodMk (fs.comp contMDiff_snd)).comp contMDiff_snd)
  have gi:ContMDiff I₄ I₄ ∞ g.symm:=
    contMDiff_fst.prodMk ((contMDiff_fst.prodMk (bs.comp contMDiff_snd)).comp contMDiff_snd)
  let N:=c30rTod5ActualPositivePolarWithTheSameAngle (C:=K) κ κp
  let F:=Y∘N
  let J:=F∘g
  have native (r t:ℝ)(y:C):J (r,t,y)=Y ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark y):=rfl
  have ps:ContMDiff I₃ I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2):=by
    have p:ContMDiff I₃ I₃ ∞ (fun z:ℝ×C=>(z.1,mark z.2)):=
      contMDiff_fst.prodMk (fs.comp contMDiff_snd)
    have same:(fun z:ℝ×C=>P.eval z.1 z.2)=mark.symm∘PK∘fun z:ℝ×C=>(z.1,mark z.2):=by
      funext z
      change P.eval z.1 z.2=mark.symm (PK (z.1,mark z.2))
      rw [label,mark.symm_apply_apply]
    rw [same]
    exact bs.comp (pkt.comp p)
  obtain ⟨δ,dp,room⟩:=
    c30rTod5_one_actual_compact_angular_body_has_true_smooth_polar_spacetime_rooms_at_every_small_balanced_reference STModel κ κp Y near
  have opened(r:ℝ)(hr:r∈Ioo (0:ℝ) δ)(y:C):
      ∃U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
        (r,0,y)∈U.source ∧ EqOn J U U.source ∧ ContMDiffAt I₄ STModel ∞ J (r,0,y) ∧
        ContMDiffAt STModel I₄ ∞ U.symm (J (r,0,y)):=by
    obtain ⟨E,hE,ee,fd,fi⟩:=room r hr (mark y)
    let U:=g.toOpenPartialHomeomorph.trans E
    have hu:(r,0,y)∈U.source:=⟨mem_univ _,hE⟩
    have fs':ContMDiffAt I₄ STModel ∞ F (g (r,0,y)):=fd
    have bs':ContMDiffAt STModel I₄ ∞ E.symm (J (r,0,y)):=fi
    have write:ContMDiffAt I₄ STModel ∞ J (r,0,y):=fs'.comp (r,0,y) (gs (r,0,y))
    have back:ContMDiffAt STModel I₄ ∞ (g.symm∘E.symm) (J (r,0,y)):=
      (gi (E.symm (J (r,0,y)))).comp (J (r,0,y)) bs'
    exact ⟨U,hu,fun x X=>ee X.2,write,back⟩
  have motion(r:ℝ)(hr:r∈Ioo (0:ℝ) ε)(w:ℝ×C)(s:ℝ):
      J (r,w.1+s,P.eval s w.2)=H.flow.eval s (J (r,w)):=flight r hr w s
  have actual(s:ℝ)(hs:l<s)(y:C):∃h:J (Real.exp (-s),0,y)∈H.outside,
      k.symm (s,y)=H.actualOrbitProjection ⟨J (Real.exp (-s),0,y),h⟩:=by
    have eq:J (Real.exp (-s),0,y)=Y ((Real.exp (-s),Real.exp (-s)),mark y):=by rw [native];simp
    obtain ⟨h,hq⟩:=read s hs y
    refine ⟨eq.symm ▸ h,hq.trans (congrArg H.actualOrbitProjection (Subtype.ext eq.symm))⟩
  let a:=max (max l (-Real.log ε)) (-Real.log δ)
  have late:l≤a:=(le_max_left _ _).trans (le_max_left _ _)
  refine ⟨ch,man,fs,bs,a,late,?_⟩
  exact c30rTod5_the_same_late_balanced_zero_clock_reference_has_its_actual_smooth_logarithmic_orbit_chart_from_its_own_spacetime_inverse
    J P ps ε ep motion k l target actual δ dp opened

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_fixed_measured_angular_correspondence_and_its_actual_two_normal_tube_make_the_true_late_orbit_product_smooth_on_the_original_clock_zero_label
