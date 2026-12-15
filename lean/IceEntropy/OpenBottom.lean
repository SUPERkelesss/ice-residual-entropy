module

public import IceEntropy.OpenWord

/-! Logarithmic moments on the first layer. The coordinate changes
between a subset of horizontal sites and its image in the port graph
are exact, including the centering term in the exponent. -/

@[expose] public section
namespace IceEntropy.OpenSheets
open Finset Layers OpenRouting ColorVertex IceWord CutTransfer Real
noncomputable section

variable {Q : Type} {n : ℕ}

def foot (n : ℕ) (p : Q) : Port (Site n Q) := (((0,p),true),0)

theorem foot_inj : Function.Injective (foot (Q := Q) n) :=
  fun _ _ h => congrArg (fun k : Port (Site n Q) => k.1.1.2) h

def lift (n : ℕ) (g : Q → ℝ) (k : Port (Site n Q)) := g k.1.1.2

def observable (T : Finset Q) (g : Q → ℝ) (x : Mask Q) :=
  exp (∑ p ∈ T, g p * centered (x p))

variable [Fintype Q] [DecidableEq Q]

theorem exposed (d : Fin (n+1) → Offsets Q) (T : Finset Q) :
    Exposed (graph d) (wired n T) (T.image (foot n)) := by
  intro p hp
  constructor
  · intro h
    obtain ⟨q,_,eq⟩ := mem_image.mp h
    exact Bool.false_ne_true (congrArg (fun k : Port (Site n Q) => k.1.2) eq.symm)
  intro h
  obtain ⟨q,hq,eq⟩ := mem_image.mp h
  have di : Function.Injective (dst (N := Site n Q)) := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    simp [dst]
  have pe : p = ((Fin.last n,q),0) :=
    (graph d).injective ((di (show dst (graph d p) = dst ((0,q),0) from eq.symm)).trans
      (close d q).symm)
  exact (closing _ _).mp (pe ▸ hp) hq

omit [Fintype Q] in
theorem footprint (g : Q → ℝ) (T : Finset Q) (z : State (Site n Q)) :
    observable T g (first z) =
      exp (reward (T.image (foot n)) (lift n g) z) *
        exp (-(∑ p ∈ T.image (foot n), lift n g p * (1/2))) := by
  rw [observable,← exp_add,← sub_eq_add_neg,reward,sum_image foot_inj.injOn,
    sum_image foot_inj.injOn,← sum_sub_distrib]
  exact congrArg exp (sum_congr rfl fun p _ => by rw [centered,mul_sub]; rfl)

def logMoment (M : Mat Q) (T : Finset Q) (g : Q → ℝ) :=
  log (openSum M T (fun x _ => observable T g x) / mass M T)

theorem action_eq (q : Offsets Q) (b : Bool) (v : List Bool) (T : Finset Q) (g : Q → ℝ) :
    logMoment (wordMat (WordBasis.arrow q) (b::v)) T g =
      action (graph (order q b v)) (wired v.length T)
        (T.image (foot v.length)) (lift v.length g) := by
  let r := graph (order q b v)
  let w := wired v.length T
  let t := T.image (foot v.length)
  let a := lift v.length g
  let c := ∑ p ∈ t, a p * (1/2)
  have den : mass (wordMat (WordBasis.arrow q) (b::v)) T = raw r w t 0 := by
    rw [mass,contraction]
    simp [raw,r,w,reward]
  have num : openSum (wordMat (WordBasis.arrow q) (b::v)) T (fun x _ => observable T g x) =
      raw r w t a * exp (-c) := by
    rw [contraction,raw,OpenRouting.count,OpenRouting.count,sum_mul]
    exact sum_congr rfl fun z _ => footprint g T z.val
  rw [logMoment,den,num,log_div (mul_pos (raw_pos _ _ _ _) (exp_pos _)).ne'
    (raw_pos _ _ _ _).ne',log_mul (raw_pos _ _ _ _).ne' (exp_pos _).ne',log_exp]
  change _ = log (raw r w t a) - log (raw r w t 0) - c
  ring

end
end IceEntropy.OpenSheets
