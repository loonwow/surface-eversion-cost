/- The stretches of s and how the surface is cut up for each of them. These are all the data of the check. -/
import Program
namespace Cert
/-- which derivative; centre and half width in units of 2^-20 -/
def stretches : List Jb := [
  ⟨2, 32768, 32768⟩,
  ⟨0, 88768, 23232⟩,
  ⟨0, 140000, 28000⟩,
  ⟨0, 213000, 45000⟩,
  ⟨0, 310500, 52500⟩,
  ⟨0, 414000, 51000⟩,
  ⟨0, 499500, 34500⟩,
  ⟨0, 556500, 22500⟩,
  ⟨0, 601500, 22500⟩,
  ⟨0, 648000, 24000⟩,
  ⟨0, 696000, 24000⟩,
  ⟨0, 745500, 25500⟩,
  ⟨0, 802500, 31500⟩,
  ⟨0, 886500, 52500⟩,
  ⟨0, 993788, 54788⟩,
  ⟨3, 16384, 16384⟩,
  ⟨1, 56884, 24116⟩,
  ⟨1, 100500, 19500⟩,
  ⟨1, 141000, 21000⟩,
  ⟨1, 181500, 19500⟩,
  ⟨1, 220500, 19500⟩,
  ⟨1, 259500, 19500⟩,
  ⟨1, 295500, 16500⟩,
  ⟨1, 330000, 18000⟩,
  ⟨1, 367500, 19500⟩,
  ⟨1, 408000, 21000⟩,
  ⟨1, 451500, 22500⟩,
  ⟨1, 499500, 25500⟩,
  ⟨1, 553500, 28500⟩,
  ⟨1, 612000, 30000⟩,
  ⟨1, 670500, 28500⟩,
  ⟨1, 726000, 27000⟩,
  ⟨1, 781500, 28500⟩,
  ⟨1, 840000, 30000⟩,
  ⟨1, 900000, 30000⟩,
  ⟨1, 960000, 30000⟩,
  ⟨1, 1019288, 29288⟩]
/-- how the four pieces of the half sphere are cut up, for all stretches at once. At each patch, one letter for every stretch that needs it, in order: l = used as it is, x/y = halved in x/y;
    a number after a letter says how many stretches in a row have it, no number means all the rest. Then the two halves follow, first for the x-stretches, then for the y-stretches. -/
def cuts : List String := [
  "xyyyx15l6xy4l4y2llly11l2y2l12ylx1lllxy15l13yx1lllx3l5x1llly15l6yx3l5x2lllx11l2x2l11xllxyy15l1y1l2yx11l2x2l14xllx15l3xy1llly1lllyx15l4xy2l6y2l7y1l11ylly2l6y2l7y1l10yllx15l3xl8y2l6y7l6yl4x1llll3x3llll8y2l8y3l5yllyy17l1yx15l5xllx15l4xy1llllx15y5xyl8y2l6y1l10ylll16x2l10xllyl16x3l9x2llllllyyxy15l1yx15l3xy1l7y2l6y5l7yl3x2lllll17x1l11xllx15l5xlly15l5yx15l1xllx4l2x5l3x1l13xllx15l1x1l1xy15l4yx10l17xllx2llly12l1y2l16ylly15l1y1l2yx15l3xy10lx1lllly3lllx11l2x2l6xy2llly1lllyyyx15l6xy15l7ylly15l6yllxy15l6yx2l5x3l4x1l12xllx12l1x2l6xlly15l7x4yllx1l7x2l12xllx2l5x3l11xllxyx15l1y1l2y2xyll15x3lllyll17x1llllly15l5yx15l1xl16x2llllx2l5x4l2x2l2x4l3xllyx2y5x1y7l6yyllll5x2l7x3l6xlll5x2l7x4l6xlly15l8yl8x2l6x2llllyx15y6xyy15l2yl8x2l3x2l11xllly10lllyy2l3y10l3y1l9yllllly15l6x3yllx5l2x3l5x7ly1llllx2l15x6lll",
  "xxyyyx15l15xllx15l9xy3l4y4l2y2l9ylly15l6yllxyy15l12ylly15l6y1l1yl8x2l16xlll7x3l16xllyy15l10yll8x2l13xlly15l8yx2l5x3l15xllx1l6x3l15xllyyx15l1x1l2xy15l6yx1l6x3l14xllly15l11yllx15l9xy15l7ylly3l1y11l11y1llly15l8yx15l7xl8y2l3y2l6ylllx2l4x5l2x2l10xllyyyy2x6y2x5l13x5ylllxllx15l1x1l4xy15l9ylly15l10yllyx17l1xy15l10ylx1l7x2l13xlly15l13yll6x8lllx15l6xy15l7yx2l5x3l11xllx1l7x2llly4x3y4x2y2l11ylll3x6llll4x2lllyy17l3yx15l9xy11l2y2l6ylly2l3y5lllx15l14xlly15l14yx15l5xlll7y4l2y2lllyxyyx15l13xy2l6y2llly1lllx15l11xy15l6ylly3l4y4l1y3l7yllyx15l12xy15l5yl13x1llll4x11llly15l6yl12y2llll5x4y6lllllx15l15xy15l4yl4x10llll4y6llly15ll5x2y7llllll5y6ll3y2llll3x2lllyx15l6y10xyll8y2l1y4l4yllyll13y2llllly15l11yx15l6xy1l2y12l3yll7y6llll5y10lll8y1lllx15l9xl3y12ll4y7lll1y2llxlll2y6ll3x2lyllylll1x4llll5y10ll2y5lll1y2llll1y5ll2y2llll1x3lylllyx15l1x1l4xy15l8yx15l6xy1l3y7llll4y7ll1y5llllx15lll6y4lllx15l12yyl4y7ll1y5ll1xlll1x2llll1y2ll1xllll5y5lllyl4y6ll1yl1y2xlllll1x1l1x1llll1y2llll4y3lllllx15l8x1y3xy1x2y12l6yllx1l1x11ll4y3llll4y3llll5x3l4x1llly15l7yx1l2x9l1x2llllll",
  "xxyyyx15l10xy15l5ylly2l5y3l4y1l10y1lllx15l8xy15l2x4yllll21xlly15l5yllyx15l6xy15l3y1x5yy3llll1y3llllly15l5y1x7yy3llll2y2lllllx15l5xy3l3y5l2y2l5x6yll2y3llllly1l7y2l4y1l7x8yl1x5llll2yllllyyx15l5xx1l4y5l9x7y1ll3y1llll3y4llllll21xl1y5ll1x2lllx3llll1y8ll2x3llll1x3lllx15l6xy1l17x6llllll19x8ll1y3llll2y4ll1x2llllyx11l2x2l8xl17y4llll16x5lllx3l5x2l4x1l10xl8y6llll8x5lllyyy17l4yx15l12xy1llllx15l9xy1l5y5l2y2l4ylll5y5l4y1llly17l3yx15l10xy1l3y2l1y3l3y1x1l1y3xlllly1l3y2l2y3l2y2l5yllx15l9xl8y2l3y2l3yl7x3llll3x1l1xlll4y1l2y8l6yll7x2l2xllyy17l3yx15l8xl13y2l2yl1x1l1xl2x2y2llllll4y3llll2xl1x4llll2y4llll9y1l1y4l4yl3x2l2xl1y1l2y2llll1y1llll4xl3x4lllx1l3x3lllx4l3x8l8xl13xy5ll1x3llll1x2llll1y6ll1x4llll1x2llll11x1l3xl1y7ll1x4lllx4llll2yl2x3lll1yllx5ll1y2llll2y2llly17l4yx1l7x2l3x2l7xl6x6ll1y2llll1y3ll1x1lllll7x7ly5ll1x3llll1x2llll1y5lxl1y2llll2y2lllx4llll22xl1x4llll2x5ll1x1llll1y1x1lllllyyx15y14xyx1l4x5l4x1lllx4y6x5l5xlll1x1l1xllxllylx1l2x7ll2y2llllllxy16l11yx15l10xl3y3l2y2llll3y3lllx5y3x2y2x3l8xl3y7llll5y2lllll3xlly15l17yx1l2y1x2y4ll1ylll1ylllly1l2y8l2y1ll3x2llll3x1y3x1lllllyxy16l8yx1l4y4x6l8xl1y6l1yl4x2l4xlll4x2l1xl1y1l2ylly2lll1xlll1y6l5yl4x1llll4x2lylly1llll3xllll7x8l6xl6y1x1l2xyy1l2yll1x3llll2x4ly3llll1y2llly1l1yx1l2xy1l1y1llly1lllx1l1xl1y3llll2y2lllxllll5y3l4yl1x2l2xy1x1l1yyllylllly2lll1xlll1xl1y1l1yx1lllll1y1lxllly15l14yl5y10ll1y4x2l1x1llll2xlll3xlll3y4xl1y1lllllll7y8l5yl4x4ll2xylly1llll2y1llll5x3l1xl1x2lyllylll1y2lllx15y12xyl9x1l2x3l2xl3xl2y6ll1x4ll1y2llll1y2llll1x3llll3yl1y4ll1x2lllll1x2llll2y2l2yl1x1l2xl1y3lllll3x4llll14x1l1xl2y6ll1x4lllll4y5lllyl13y1x1l5y1xyx1lllly1l2yllx1lllll14x1l5xllll",
  "xxyyyx4l3x3l4x1l10x7y2xl10y5llll11y4lllx1llllx15l8xy1l19y2llllx15y5xy15l1yx1l8x1l10x9lllx15l4xll8y2l4y1l3ylly15l1y1l1yy1l6x3l3x2l6xlllly1l2x12l6xl5x3l2x2l2xlllllllyx15y6xx15y3xyllyl6y9l2y2x6yy3lllylllll8y2l8y4lllllyl3x12l6xl2y10l1yl3x7l1xlll2x8l1xl9y5llll6y2l2ylll3y9l3yll2x7l2xl5y2l1yllll4x11l5xl1y10l1yl2x8l1xll6y2l2ylll12x4llll1y3x7l2y2xyl1y1l2y3l1ylllyl5y2l3ylll5y2l3yllllllyx15l8xl6x4l2x3l5xlll5x10l4xll3y4l1y2l3yllx15l11xl8y2l3y2l4ylllyyy17l3yy1l13x1l9xl2y5llll3y5llllly3x1l3x8l9xlllly17l3yx15l10xllx15l11xl8x2l4x1llllyy17l3yx15l11xl7y8l3ylllx2l1x12l10xl4y3x7l1y3xyl5y2l3y1llll1y1l2y3l1ylly7l1yllll2x1l2xlll7y2l4y1llly17l4yx2l1x12l9xl5y9l1yl1x8l2xlll8x1l4x3llll7y3l2y2l6yllx1l4x10l11xllyyyx15l11xy1l13y1l3yl3x5lllly1l18yllx16l9xy2l6y2l4y1l8ylly1lllx17y10xyy2lllly15l2ylll8xlllyxy16l9ylly15l14yllyx15l14xl8y2llllx15l15xy1l7y2llll"]
end Cert
