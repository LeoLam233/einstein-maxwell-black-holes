import C30RTod5TheSameActualTerminalChartKeepsBothTheNativeInnerAngleStructuresAndTheTrueRoundOuterSphereSmoothlyR3
import C30RTod5TheTrueHarmonicOuterAngleCarriesItsLiteralRoundBilinearMetricAndTheExactlyOrthogonalCartesianRadialLegR4
import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.SpinObstruction
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "IZ" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
local notation "S₁" => ({(1:ℝ)}:Set ℝ)
variable {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
  {I:Type v}{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
  [Fact (Module.finrank ℝ SpaceModel=2+1)]
local notation "V" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Ix" => Option I

/-- This puts the round ADM screen and the intrinsic inner screens
and both of their end velocities in the very same heterogeneous
angular book as the terminal readers. No globally chosen standard
sphere coordinates for an inner angle are needed. -/
theorem c30rTod5_the_same_registered_typed_angular_fields_pay_all_original_cap_overlap_inputs_in_their_existing_heterogeneous_rooms
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (outerSmooth:letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang (none:Ix)):=B.ch (none:Ix)
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ULift.{u} ActualEndUnitSphere):=B.ch (none:Ix)
      let F : Ang (none:Ix) ≃ₜ ActualEndUnitSphere := Homeomorph.ulift
      ContMDiff IZ (𝓡 2) ∞ (F:Ang none→ActualEndUnitSphere) ∧
        ContMDiff (𝓡 2) IZ ∞ (F.symm:ActualEndUnitSphere→Ang none))
    (P:∀i:I,letI : ChartedSpace Ω (Y i):=B.ch (some i)
      C30RTod5FixedNativePhysicalTerminalCapAngles (Y i)):
    letI : ∀i:Ix,ChartedSpace (V i) (Ang i):=B.ch
    letI (i:I) : ChartedSpace Ω (Y i):=B.ch (some i)
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang (none:Ix)):=B.ch (none:Ix)
    ∃ G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels («V»:=V) Ang,
      (∀s,∀ y:Ang none,G.Γ none s y=1 ∧
        G.γ none s y=c30rTod5ActualOuterIntrinsicRoundGram (fun x:Ang none=>x.down) y ∧
        G.Yfield none s y=0 ∧ G.Wfield none s y=0) ∧
      (∀i:I,∀s y,G.Γ (some i) s y=(P i).Γ y ∧ G.γ (some i) s y=(P i).γ y ∧
         G.Yfield (some i) s y=(P i).Y y ∧ G.Wfield (some i) s y=(P i).W y) ∧
      (∀i y,0<G.Γ i 1 y ∧ (∀u v,G.γ i 1 y u v=G.γ i 1 y v u) ∧ ∀u,u≠0→0<G.γ i 1 y u u) ∧
      ∀j:(Σi:Ix,Ang i),
        let U:Set (ℝ×Ω):=S₁×ˢ(B.angle j.1 j.2).target
        ContDiffOn ℝ ∞ (G.capGamma B.angle j) U ∧ ContDiffOn ℝ ∞ (G.capScreen B.angle j) U ∧
        ContDiffOn ℝ ∞ (G.capY B.angle j) U ∧ ContDiffOn ℝ ∞ (G.capW B.angle j) U:=by
  letI : ∀i:Ix,ChartedSpace (V i) (Ang i):=B.ch
  letI (i:I) : ChartedSpace Ω (Y i):=B.ch (some i)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang (none:Ix)):=B.ch (none:Ix)
  let F:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
  have fs:ContMDiff IZ (𝓡 2) ∞ F:=outerSmooth.1
  have fi:ContMDiff (𝓡 2) IZ ∞ F.symm:=outerSmooth.2
  let P₀(i:Ix):Ang i→ℝ:=
    match i with
    | none=>fun _=>1
    | some i=>(P i).Γ
  let G₀(i:Ix)(y:Ang i): V i→L[ℝ]V i→L[ℝ]ℝ:=by
    cases i with
    | none=>exact c30rTod5ActualOuterIntrinsicRoundGram F y
    | some i=>exact (P i).γ y
  let Z(i:Ix)(y:Ang i):V i:=by
    cases i with
    | none=>exact 0
    | some i=>exact (P i).Y y
  let W(i:Ix)(y:Ang i):V i:=by
    cases i with
    | none=>exact 0
    | some i=>exact (P i).W y
  let G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels («V»:=V) Ang:=
    ⟨(fun i _ y=>P₀ i y),(fun i _ y=>G₀ i y),(fun i _ y=>Z i y),(fun i _ y=>W i y)⟩
  refine ⟨G,fun _ _=>⟨rfl,rfl,rfl,rfl⟩,fun _ _ _=>⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i y
    cases i with
    | some i=>exact (P i).positive y
    | none=>
      let e:=B.angle none y
      have ys:y∈e.source:=B.angleCover _ _
      let x:=e y
      have xs:x∈e.target:=e.map_source ys
      obtain ⟨_,round⟩:=c30rTod5_the_native_round_outer_screen_is_smooth_strictly_positive_and_is_the_same_cartesian_radial_split
        F fs fi e (B.angleSmooth none y) (B.angleInvSmooth none y)
      obtain ⟨sym,pos,_,eq,_⟩:=round x xs
      let d:Ω→L[ℝ]V (none:Ix):=mfderiv PC IZ e.symm x
      let d₀:V (none:Ix)→L[ℝ]Ω:=mfderiv IZ PC e y
      have idf:((e.symm:Ω→Ang none)∘(e:Ang none→Ω))=ᶠ[𝓝 y] id:=
        (e.open_source.eventually_mem ys).mono (fun z Z=>e.left_inv Z)
      have ei:MDifferentiableAt PC IZ (e.symm:Ω→Ang none) x:=
        ((B.angleInvSmooth none y).contMDiffAt (e.open_target.mem_nhds xs)).mdifferentiableAt (by simp)
      have es:MDifferentiableAt IZ PC (e:Ang none→Ω) y:=
        ((B.angleSmooth none y).contMDiffAt (e.open_source.mem_nhds ys)).mdifferentiableAt (by simp)
      have inv(a:V (none:Ix)):d (d₀ a)=a:=by
        calc
          _=(mfderiv IZ IZ ((e.symm:Ω→Ang none) ∘ (e:Ang none→Ω)) y) a:=
            (mfderiv_comp_apply (I:=IZ) (I':=PC) (I'':=IZ) y ei es a).symm
          _=a:=by
            have he := idf.mfderiv_eq (I:=IZ) (I':=IZ)
            exact (DFunLike.congr_fun he a).trans (by rw [mfderiv_id];rfl)
      have tmp(a b:V (none:Ix)):
          G.γ none 1 y a b =
          inner ℝ ((fderiv ℝ (fun z:Ω=>(F (e.symm z)).val) x) (d₀ a))
            ((fderiv ℝ (fun z:Ω=>(F (e.symm z)).val) x) (d₀ b)):=by
        have p:=eq (d₀ a) (d₀ b)
        change G.γ none 1 (e.symm x) (d (d₀ a)) (d (d₀ b))=_ at p
        exact (congrArg (fun y=>G.γ none 1 y a b) (e.left_inv ys)).symm.trans
          (by rwa [inv a,inv b] at p)
      refine ⟨zero_lt_one,fun a b=>by rw [tmp,tmp];exact real_inner_comm _ _,?_⟩
      intro a an
      have hn:d₀ a≠0:=by intro p;apply an;exact (inv a).symm.trans (by rw [p,map_zero])
      rw [tmp]
      exact pos _ hn
  · rintro ⟨i,y⟩
    intro U
    let e:=B.angle i y
    have inside:MapsTo (Prod.snd:ℝ×Ω→Ω) U e.target:=fun _ h=>h.2
    cases i with
    | some i=>
      have ⟨g,a,Y,W⟩:=(P i).smooth (B.angle (some i) y) (B.angleSmooth (some i) y) (B.angleInvSmooth (some i) y)
      exact ⟨g.comp contDiff_snd.contDiffOn inside,a.comp contDiff_snd.contDiffOn inside,
        Y.comp contDiff_snd.contDiffOn inside,W.comp contDiff_snd.contDiffOn inside⟩
    | none=>
      let e:=B.angle none y
      obtain ⟨a,read⟩:=c30rTod5_the_native_round_outer_screen_is_smooth_strictly_positive_and_is_the_same_cartesian_radial_split
        F fs fi e (B.angleSmooth none y) (B.angleInvSmooth none y)
      refine ⟨contDiffOn_const,?_,?_,?_⟩
      · have f:ContDiffOn ℝ ∞ (fun s:ℝ×Ω=>
          (innerSL ℝ : SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ).bilinearComp
            (fderiv ℝ (fun z:Ω=>(F (e.symm z)).val) s.2)
            (fderiv ℝ (fun z:Ω=>(F (e.symm z)).val) s.2)) U:=
          a.comp contDiff_snd.contDiffOn inside
        apply f.congr
        intro s S
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        exact (read s.2 S.2).2.2.2.1 u v
      · refine (contDiffOn_const (c:=(0:Ω)) : ContDiffOn ℝ ∞ (fun _:ℝ×Ω=>(0:Ω)) U).congr ?_
        intro s _
        change mfderiv IZ PC (B.angle none y) ((B.angle none y).symm s.2) (0:V none)=0
        exact map_zero _
      · refine (contDiffOn_const (c:=(0:Ω)) : ContDiffOn ℝ ∞ (fun _:ℝ×Ω=>(0:Ω)) U).congr ?_
        intro s _
        change mfderiv IZ PC (B.angle none y) ((B.angle none y).symm s.2) (0:V none)=0
        exact map_zero _
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_registered_typed_angular_fields_pay_all_original_cap_overlap_inputs_in_their_existing_heterogeneous_rooms
