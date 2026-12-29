import Weight.SharpGainCalc

/-!
# Polynomial certificates on the closed half interval

The geometric estimate keeps the zeroth term separate. This yields the
factor `(2-3*r^2)/(2-r^2)`. The polynomial `splitPoly` bounds this factor
times the quadratic slack. The last two certificates clear the denominators
of the differential inequalities separately. Each expansion is an identity
in the basis `r^j * (1-2*r)^(n-j)`, including both endpoints.
-/

namespace Weight.Sharp

noncomputable section

def splitPoly (r : ℝ) : ℝ :=
  (9934 - 22068*r - 9936*r^2 + 59156*r^3 - 83162*r^4 + 48193*r^5)/10000

def sparePoly (r : ℝ) : ℝ :=
  (9954 + 837*r - 26056*r^2 + 20068*r^3 - 11888*r^4)/10000

def pairPoly (r : ℝ) : ℝ :=
  (9689 - 11282*r - 96984*r^2 + 537255*r^3 - 1406032*r^4 +
    1705030*r^5 - 753935*r^6)/10000

def W (r : ℝ) : ℝ := 1+r^2+r^4
def M (r : ℝ) : ℝ := 12*(1+r)*(1+r^2)^2
def N (r : ℝ) : ℝ := 6*(1-r^2) - 4*r - 6*r*(slope r)^2
def P (r : ℝ) : ℝ := 6*splitPoly r*(1+r)*(1+r^2)^2 + N r
def E (r : ℝ) : ℝ := (1+r^2)*(2-3*r^2) - r^4*(2-r^2)
def H (r : ℝ) : ℝ := (1-r^2)*(2-r^2)*W r + 2*r^2*(1+r^2)*(2-3*r^2)

def T (r : ℝ) : ℝ :=
  let u := (1-r)*W r+r^5
  ((1-r)^2*W r-u*r^2-2*(1+r^2)*r^5)*(1-r^2)^3 -
    (u*r^3+W r*(1-r)^3)*r*(1-r^2)^2/3 -
    (u*r^5+W r*(1-r)^5)*r^3*(3/160)

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem N_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    0 < N r := by
  have he : 0 ≤ 1-2*r := by linarith
  have key : N r =
      r^7/10 + (2880*(1-2*r)^7 + 38320*r^1*(1-2*r)^6 + 220200*r^2*(1-2*r)^5 +
       601755*r^3*(1-2*r)^4 + 1330180*r^4*(1-2*r)^3 + 1283340*r^5*(1-2*r)^2 +
       514560*r^6*(1-2*r)^1 + 71632*r^7)/480 := by
    unfold N slope
    ring
  rw [key]
  positivity

theorem splitPoly_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    0 < splitPoly r := by
  have he : 0 ≤ 1-2*r := by linarith
  have key : splitPoly r =
      r^5/10 + (9934*(1-2*r)^5 + 77272*r^1*(1-2*r)^4 + 210880*r^2*(1-2*r)^3 +
       264628*r^3*(1-2*r)^2 + 122774*r^4*(1-2*r)^1 + 2805*r^5)/10000 := by
    unfold splitPoly
    ring
  rw [key]
  positivity

theorem slack_cert {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    0 ≤ T r*(2-3*r^2) - splitPoly r * W r * (1-r^2)^3 * (2-r^2) := by
  have he : 0 ≤ 1-2*r := by linarith
  have key : T r*(2-3*r^2) - splitPoly r * W r * (1-r^2)^3 * (2-r^2) =
      (792*(1-2*r)^18 + 13328*r^1*(1-2*r)^17 + 85700*r^2*(1-2*r)^16 + 227982*r^3*(1-2*r)^15 +
       84158*r^4*(1-2*r)^14 + 521757*r^5*(1-2*r)^13 + 13207157*r^6*(1-2*r)^12 +
       69678779*r^7*(1-2*r)^11 + 185786011*r^8*(1-2*r)^10 + 288588068*r^9*(1-2*r)^9 +
       269291347*r^10*(1-2*r)^8 + 187768628*r^11*(1-2*r)^7 + 229031498*r^12*(1-2*r)^6 +
       350406910*r^13*(1-2*r)^5 + 321043012*r^14*(1-2*r)^4 + 150180432*r^15*(1-2*r)^3 +
       33778972*r^16*(1-2*r)^2 + 8017098*r^17*(1-2*r)^1 + 3095460*r^18)/60000 := by
    unfold T splitPoly W
    ring
  rw [key]
  positivity

theorem spare_cert {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    0 ≤ (1-r^2)*W r*E r - sparePoly r*(1+r^6)*H r := by
  have he : 0 ≤ 1-2*r := by linarith
  have key : (1-r^2)*W r*E r - sparePoly r*(1+r^6)*H r =
      (92*(1-2*r)^18 + 1638*r^1*(1-2*r)^17 + 11638*r^2*(1-2*r)^16 + 39273*r^3*(1-2*r)^15 +
       70202*r^4*(1-2*r)^14 + 399858*r^5*(1-2*r)^13 + 3976592*r^6*(1-2*r)^12 +
       21505254*r^7*(1-2*r)^11 + 69925852*r^8*(1-2*r)^10 + 147487148*r^9*(1-2*r)^9 +
       205840812*r^10*(1-2*r)^8 + 190544698*r^11*(1-2*r)^7 + 133811868*r^12*(1-2*r)^6 +
       127960248*r^13*(1-2*r)^5 + 169678990*r^14*(1-2*r)^4 + 160027691*r^15*(1-2*r)^3 +
       83102074*r^16*(1-2*r)^2 + 19085632*r^17*(1-2*r)^1 + 576640*r^18)/10000 := by
    unfold sparePoly E H W
    ring
  rw [key]
  positivity

theorem pair_cert {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    0 ≤ (1-r^2)*P r*(W r)^2 -
      pairPoly r*(1+r^6)*(M r*(1+r^6)+2*r^3*P r*W r) := by
  have he : 0 ≤ 1-2*r := by linarith
  have key : (1-r^2)*P r*(W r)^2 -
      pairPoly r*(1+r^6)*(M r*(1+r^6)+2*r^3*P r*W r) =
      (100080000*(1-2*r)^29 + 2944000000*r^1*(1-2*r)^28 + 37162400000*r^2*(1-2*r)^27 +
       250580616064*r^3*(1-2*r)^26 + 872868967032*r^4*(1-2*r)^25 +
       1298509582456*r^5*(1-2*r)^24 + 10712118659001*r^6*(1-2*r)^23 +
       192507061243376*r^7*(1-2*r)^22 + 1640730661035469*r^8*(1-2*r)^21 +
       8706537463604439*r^9*(1-2*r)^20 + 32531318710336261*r^10*(1-2*r)^19 +
       90785266243886257*r^11*(1-2*r)^18 + 197926196170334286*r^12*(1-2*r)^17 +
       362721530487024571*r^13*(1-2*r)^16 + 643669230363186822*r^14*(1-2*r)^15 +
       1263374209534792759*r^15*(1-2*r)^14 + 2597695238777568182*r^16*(1-2*r)^13 +
       4804855358005552539*r^17*(1-2*r)^12 + 7315590833741924973*r^18*(1-2*r)^11 +
       8933324788148845867*r^19*(1-2*r)^10 + 8787258268797792573*r^20*(1-2*r)^9 +
       7123304828630488736*r^21*(1-2*r)^8 + 4933432608539268857*r^22*(1-2*r)^7 +
       3006464286993328778*r^23*(1-2*r)^6 + 1595026790655020252*r^24*(1-2*r)^5 +
       694762904055385700*r^25*(1-2*r)^4 + 229904668498223000*r^26*(1-2*r)^3 +
       53626382466952500*r^27*(1-2*r)^2 + 8025669285337500*r^28*(1-2*r)^1 + 592385279962500*r^29)/300000000 := by
    unfold pairPoly P M N W splitPoly slope
    ring
  rw [key]
  positivity

end

end Weight.Sharp
